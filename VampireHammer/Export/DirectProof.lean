import VampireHammer.Lemma
import VampireHammer.Options
import VampireHammer.GoalPreparation
import VampireHammer.UnfoldingPlan
import VampireHammer.Replay.Diagnostics
import VampireHammer.Export.SearchBudget
import Lean.Meta.Tactic.Backtrack


register_option vampire.directProof : Bool := {
  defValue := true
  descr := "Try to close the goal from the selected facts without translation before calling Vampire"
}

register_option vampire.directProofHeartbeats : Nat := {
  defValue := 2000
  descr := "Shared heartbeat allowance for optional direct proof attempts (0 disables them)"
}

namespace VampireHammer.Export.Internal

open Lean Meta

/-- Eliminate at most eight variables using selected equality proofs, then
try reflexivity. Lean's dependent substitution updates implicit parameters and
transports proof fields too; first-order specialization cannot retain these
connections. No unselected hypothesis is used to close the goal. -/
private def proveBySelectedSubstitution? (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  let saved ← saveState
  try
    let candidate ← mkFreshExprMVar target .syntheticOpaque
    let mut goal := candidate.mvarId!
    let mut substitution : FVarSubst := {}
    let mut count := 0
    for fact in facts do
      if count >= 8 then break
      unless fact.params.isEmpty do continue
      let proof := substitution.apply fact.proof
      let changed ← goal.withContext do
        let type ← inferType proof
        let some (_, left, right) := type.eq? | return none
        unless left.isFVar || right.isFVar do return none
        let stepSaved ← saveState
        try
          let asserted ← goal.assert `selectedEquality type proof
          let (hypothesis, asserted) ← asserted.intro1
          let (nextSubstitution, nextGoal) ← substEq asserted hypothesis substitution
          return some (nextSubstitution, nextGoal)
        catch error =>
          trace[vampire] "Selected equality substitution skipped: {error.toMessageData}"
          stepSaved.restore
          return none
      if let some (nextSubstitution, nextGoal) := changed then
        substitution := nextSubstitution
        goal := nextGoal
        count := count + 1
    if count == 0 then throwError "no selected equality"
    if (← goal.getType).heq?.isSome then goal.hrefl else goal.refl
    let proof ← instantiateMVars candidate
    if proof.hasMVar then throwError "incomplete substitution proof"
    return some proof
  catch error =>
    trace[vampire] "Selected equality substitution did not close the goal: {error.toMessageData}"
    saved.restore
    return none


/-- Constructor equalities with dependent proof fields may lose their shared
head during first-order specialization. Prove a simple injectivity equivalence
using Lean's no-confusion principle and equality substitution instead. Only
newly introduced branch hypotheses are used, respecting explicit hints. -/
private def proveConstructorEquivalence? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let sides? := match target.iff? with
    | some sides => some sides
    | none => match target.eq? with
      | some (type, left, right) => if type == mkSort .zero then some (left, right) else none
      | none => none
  let some (left, right) := sides? | return none
  let env ← getEnv
  let isConstructorEquality := fun proposition =>
    match proposition.eq? with
    | some (_, a, b) =>
      a.getAppFn.isConst && b.getAppFn.isConst &&
        match env.find? a.getAppFn.constName!, env.find? b.getAppFn.constName! with
        | some (.ctorInfo first), some (.ctorInfo second) => first.induct == second.induct
        | _, _ => false
    | none => false
  unless isConstructorEquality left || isConstructorEquality right do return none
  let saved ← saveState
  try
    let candidate ← mkFreshExprMVar target .syntheticOpaque
    let mut goal := candidate.mvarId!
    if target.iff?.isNone then
      let [equivalence] ← goal.apply (mkConst ``propext)
        | throwError "unexpected proposition extensionality result"
      goal := equivalence
    let branches ← goal.apply (mkConst ``Iff.intro)
    unless branches.length == 2 do throwError "unexpected equivalence branches"
    for branch in branches do
      let (hypothesis, body) ← branch.intro1
      body.withContext do
        let hypothesisType ← instantiateMVars (← hypothesis.getType)
        if isConstructorEquality hypothesisType then
          match ← injection body hypothesis with
          | .solved => pure ()
          | .subgoal remaining equalities _ => remaining.withContext do
            let mut closed := false
            for equality in equalities do
              if ← isDefEq (← equality.getType) (← remaining.getType) then
                remaining.assign (mkFVar equality)
                closed := true
                break
            unless closed do throwError "injection did not supply the conclusion"
        else if (← whnf hypothesisType).isConstOf ``False then
          body.assign (mkApp2 (mkConst ``False.elim [.zero]) (← body.getType) (mkFVar hypothesis))
        else
          let (_, body) ← substEq body hypothesis
          body.refl
    let proof ← instantiateMVars candidate
    if proof.hasMVar then throwError "incomplete constructor equivalence proof"
    trace[vampire] "Closed constructor equivalence by checked injection and substitution"
    return some proof
  catch error =>
    trace[vampire] "Constructor equivalence did not close the goal: {error.toMessageData}"
    saved.restore
    return none

/-- Discharge at most eight application premises by exact collected facts.
No local hypothesis is consulted unless it belongs to the selected fact set. -/
private def dischargeSelectedPremises (goals : List MVarId) (facts : Array Lemma) :
    MetaM Bool := do
  if goals.length > 8 then return false
  for goal in goals.reverse do
    if ← goal.isAssigned then continue
    let mut closed := false
    for fact in facts[:min 64 facts.size] do
      let saved ← saveState
      try
        let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
        let fact := fact.instantiateLevelParamsArray levels
        if ← isDefEq (← inferType fact.proof) (← goal.getType) then
          goal.assign fact.proof
          closed := true
          break
      catch _ => pure ()
      saved.restore
    unless closed do return false
  return true

private def selectedRules? (facts : Array Lemma) (limit : Nat) (planned : Array Name := #[])
    (propositions := false) :
    MetaM (Option SimpTheorems) := do
  let mut rules : SimpTheorems := {}
  let mut count := 0
  for fact in facts[:min facts.size limit] do
    let body := fact.type.getForallBody
    if planned.isEmpty && !propositions && body.eq?.isNone && body.iff?.isNone then continue
    -- An extensionality rule with a variable on the left would ask
    -- for the same pointwise equality that introduced this branch.
    if propositions && body.eq?.any (fun (_, lhs, _) => lhs.isBVar) then continue
    let saved ← saveState
    try
      let proof ← if planned.isEmpty then pure fact.proof else do
        let statement ← UnfoldingPlan.apply planned fact.type
        unless ← isDefEq statement fact.type do continue
        mkExpectedTypeHint fact.proof statement
      rules ← rules.add (.other (← mkFreshId)) fact.params proof
      count := count + 1
    catch _ => saved.restore
  if count == 0 then return none
  return some rules

/-- Lean's default discharger can consult the entire local context for
equation compiler hypotheses. In `only` mode, leave those premises open. -/
private def dischargeSelected : Simp.Discharge := fun type => do
  if Simp.isEqnThmHypothesis type.cleanupAnnotations then return none
  Simp.dischargeDefault? type

private def simplifySelectedBranch (goal : MVarId) (facts : Array Lemma)
    (propositions := false) : MetaM Bool :=
    goal.withContext do
  let some rules ← selectedRules? facts 16 (propositions := propositions) | return false
  let ctx ← Simp.mkContext { maxSteps := 128, zetaDelta := false } #[rules]
  let some g := (← simpTarget goal ctx (discharge? := some dischargeSelected)).1 | return true
  let saved ← saveState
  try
    g.refl
    return true
  catch _ => saved.restore
  dischargeSelectedPremises [g] facts

/-- One further application can close a quantified premise of a selected
lemma. For instance, proving monotonicity of an infimum reduces to showing a
subset relation. Introduce the element and membership proof locally before
applying a supplied implication. No other local hypotheses enter the search. -/
private def dischargeSelectedBranches (goals : List MVarId) (facts : Array Lemma) :
    MetaM Bool := do
  if goals.length > 4 then return false
  for goal in goals.reverse do
    if ← goal.isAssigned then continue
    let type ← instantiateMVars (← goal.getType)
    if type.hasMVar || !(← isProp type) then return false
    if type.isAppOf ``Eq || type.isAppOf ``Iff || type.isAppOf ``HEq then
      let saved ← saveState
      try
        goal.refl
        continue
      catch _ => saved.restore
    let beforeIntro ← saveState
    let (xs, subgoal, _) ← GoalPreparation.introduceFirstOrderGoal goal
    let closed ← subgoal.withContext do
      let extra ← xs.filterMapM fun x => do
        let type ← x.getType
        unless ← isProp type do return none
        return some (⟨⟨mkFVar x, type, .leaf "introduced"⟩, #[]⟩ : Lemma)
      let selected := extra ++ facts
      if ← dischargeSelectedPremises [subgoal] selected then return true
      for fact in selected[:min 24 selected.size] do
        unless fact.type.isForall do continue
        let saved ← saveState
        try
          let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
          let fact := fact.instantiateLevelParamsArray levels
          let pending ← subgoal.apply fact.proof { newGoals := .all }
          if ← dischargeSelectedPremises pending selected then return true
        catch _ => pure ()
        saved.restore
      -- Conditional equations can use guards introduced by the rule we
      -- applied. Only these and the supplied facts enter the simp set.
      if !extra.isEmpty && (← simplifySelectedBranch subgoal selected (propositions := true)) then
        return true
      return false
    unless closed do
      beforeIntro.restore
      unless type.isForall && (← simplifySelectedBranch goal facts) do return false
  return true

/-- Different constructors of one inductive cannot be equal. Use only a
selected equality proof; the no-confusion principle supplies the contradiction. -/
private def proveSelectedConstructorClash? (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  let env ← getEnv
  for fact in facts[:min 64 facts.size] do
    let some (_, left, right) := fact.type.eq? | continue
    let .const leftName _ := left.getAppFn | continue
    let .const rightName _ := right.getAppFn | continue
    if leftName == rightName then continue
    let some (.ctorInfo first) := env.find? leftName | continue
    let some (.ctorInfo second) := env.find? rightName | continue
    unless first.induct == second.induct do continue
    let saved ← saveState
    try
      let candidate ← mkFreshExprMVar target .syntheticOpaque
      let goal ← candidate.mvarId!.assert `selectedConstructorEquality fact.type fact.proof
      let (hypothesis, goal) ← goal.intro1
      match ← injection goal hypothesis with
      | .solved =>
        let proof ← instantiateMVars candidate
        unless proof.hasMVar do return some proof
      | _ => pure ()
    catch _ => pure ()
    saved.restore
  return none

/-- Try reflexivity or an exact application of a collected fact before export.
This also instantiates universal facts at the goal's actual parameters, even
when their types are dependent. Unsolved premises are not guessed at. Failed
applications restore the metavariable state, and only the selected facts are
considered. -/
private def compatibleConclusion (target factType : Expr) : MetaM Bool := do
  let mut conclusion := factType.consumeMData
  while conclusion.isForall do conclusion := conclusion.bindingBody!.consumeMData
  if let (.const first _, .const second _) := (target.getAppFn, conclusion.getAppFn) then
    let env ← getEnv
    if first != second && (env.find? first).any (·.isInductive) &&
        (env.find? second).any (·.isInductive) then return false
  return true

/-- Use a fresh simp set with only the selected equalities and equivalences,
including their original universe parameters. For a map through a definition
such as `op (map f x) = f (op x)`, also try the planned unfolding. -/
private def proveSelectedRewriting? (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  let sides? := target.eq?.map (fun (_, a, b) => (a, b)) <|> target.iff?
  let some (lhs, rhs) := sides? | return none
  let some rules ← selectedRules? facts 32 | return none
  let ctx ← Simp.mkContext { maxSteps := 512, zetaDelta := false } #[rules]
  let solve (type : Expr) : MetaM (Option Expr) := do
    let candidate ← mkFreshExprMVar type .syntheticOpaque
    if let some g := (← simpTarget candidate.mvarId! ctx (discharge? := some dischargeSelected)).1 then
      try g.refl
      catch _ => return none
    let proof ← instantiateMVars candidate
    if proof.hasMVar || proof.hasSorry || !(← isDefEq (← inferType proof) target) then return none
    return some proof
  if let some proof ← solve target then return some proof
  unless vampire.unfoldingPlan.get (← getOptions) do return none
  let mirrored (l r : Expr) := l.isApp && l.getAppFn.constName?.any fun name =>
    (r.find? (·.isConstOf name)).isSome
  unless mirrored lhs rhs || mirrored rhs lhs do return none
  let planned ← UnfoldingPlan.plan #[(target, .local)]
  if planned.isEmpty then return none
  let unfolded ← UnfoldingPlan.apply planned target
  if unfolded == target then return none
  solve unfolded

private def applySelected? (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  let saved ← saveState
  try
    let candidate ← mkFreshExprMVar target .syntheticOpaque
    candidate.mvarId!.refl
    let proof ← instantiateMVars candidate
    unless proof.hasMVar do return some proof
  catch _ => pure ()
  saved.restore
  let fixed := vampire.onlyFacts.get (← getOptions)
  -- The discharge pass visits goals in reverse. Preserve binder order in
  -- fixed-premise mode so a proof of P y can determine y before we visit
  -- the data argument. Keep all goals and reject any residual metavariables.
  let order := if fixed then ApplyNewGoals.all else ApplyNewGoals.nonDependentFirst
  for fact in facts do
    unless ← compatibleConclusion target fact.type do continue
    let saved ← saveState
    try
      let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
      let fact := fact.instantiateLevelParamsArray levels
      let candidate ← mkFreshExprMVar target .syntheticOpaque
      let remaining ← candidate.mvarId!.apply fact.proof { newGoals := order }
      let closed ← dischargeSelectedPremises remaining facts
      let closed ← if !closed && fixed then do
          let budget ← SearchBudget.create 550
          pure ((← budget.run (dischargeSelectedBranches remaining facts)).getD false)
        else pure closed
      if closed then
        let proof ← instantiateMVars candidate
        unless proof.hasMVar do
          trace[vampire] "Closed goal by application of a collected source fact"
          return some proof
    catch _ => pure ()
    saved.restore
  return none

/-- A selected representation equation `f x = c` can expose another
selected rule about `f`. Rewrite `c` back once, only when this introduces
a missing head. Omit the equation afterwards so it cannot undo the step. -/
private def reverseSelected? (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  let occurs (t : Expr) (n : Name) := (t.find? (·.isConstOf n)).isSome
  let mut attempts := 0
  for fact in facts[:min facts.size 24] do
    let body := fact.type.getForallBody
    let some (l, r) := (body.eq?.map (fun (_, a, b) => (a, b))) <|> body.iff? | continue
    let some lhs := l.getAppFn.constName? | continue
    let some rhs := r.getAppFn.constName? | continue
    if lhs == rhs || !occurs target rhs || occurs target lhs then continue
    unless facts.any fun f => f.proof != fact.proof && occurs f.type lhs do continue
    if attempts >= 2 then break
    attempts := attempts + 1
    let candidate ← withoutModifyingState do
      try
        let fresh ← mkFreshExprMVar target .syntheticOpaque
        let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
        let premise := (fact.instantiateLevelParamsArray levels).proof
        let step ← fresh.mvarId!.rewrite target premise (symm := true)
        unless step.mvarIds.isEmpty do return none
        let changed ← instantiateMVars step.eNew
        let rest := facts.filter (·.proof != fact.proof)
        let proof? ← match ← applySelected? changed rest with
          | some pf => pure (some pf)
          | none => proveSelectedRewriting? changed rest
        let some pf := proof? | return none
        let pf ← instantiateMVars (← mkEqMPR step.eqProof pf)
        if pf.hasMVar || pf.hasSorry then return none
        unless ← isDefEq (← inferType pf) target do return none
        Meta.check pf
        return some pf
      catch _ => return none
    if let some proof := candidate then return some proof
  return none

/-- A proposition hidden behind a definition may quantify over a
subtype. Relate the bundled binder to its carrier and guard before the
IR has to represent a proof-dependent application. -/
private def unbundle? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let (kind, domain, body) ← match ← whnfD lhs with
    | .forallE name d b bi => pure (``Subtype.forall, d, Expr.lam name d b bi)
    | .app (.app (.const ``Exists _) d) pred => pure (``Subtype.exists, d, pred)
    | _ => return none
  let subtype ← whnfD domain
  unless subtype.isAppOfArity ``Subtype 2 do return none
  let proof := mkAppN (mkConst kind subtype.getAppFn.constLevels!) (subtype.getAppArgs.push body)
  unless ← isDefEq (← inferType proof) (mkIff lhs rhs) do return none
  return some proof

/-- Single-field propositions are often stated through two different
records. A proof of one supplies the field of the other only when the
field types agree by definitional equality. -/
private def singleField? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some left := (← whnfD lhs).getAppFn.constName? | return none
  unless (getStructureInfo? env left).isSome do return none
  let #[field] := getStructureFields env left | return none
  let right ← whnfD rhs
  let .const name levels := right.getAppFn | return none
  unless (getStructureInfo? env name).isSome do return none
  let some (.inductInfo decl) := env.find? name | return none
  let [ctor] := decl.ctors | return none
  let some (.ctorInfo info) := env.find? ctor | return none
  unless info.numFields == 1 && right.getAppNumArgs == info.numParams do return none
  withLocalDeclD `h lhs fun h => do
    let value ← mkProjection h field
    let mk := mkAppN (mkConst ctor levels) right.getAppArgs
    let .forallE _ required .. ← inferType mk | return none
    unless ← isDefEq (← inferType value) required do return none
    return some (← mkLambdaFVars #[h] (mkApp mk value))

private def structuralIff? (target : Expr) : MetaM (Option Expr) := do
  let some (lhs, rhs) := target.iff? | return none
  let budget ← Export.SearchBudget.create 220
  return (← budget.run <| withoutModifyingState <| withNewMCtxDepth do
    let proof ← if let some p ← unbundle? lhs rhs then pure p
      else if let some p ← unbundle? rhs lhs then mkAppM ``Iff.symm #[p]
      else do
        let some f ← singleField? lhs rhs | return none
        let some g ← singleField? rhs lhs | return none
        mkAppM ``Iff.intro #[f, g]
    if proof.hasMVar || proof.hasSorry || !(← isDefEq (← inferType proof) target) then return none
    check proof
    return some proof).join

private def proveWithoutTranslationCore (target : Expr) (facts : Array Lemma) :
    MetaM (Option Expr) := do
  if let some proof ← applySelected? target facts then return some proof
  if let some proof ← structuralIff? target then return some proof
  let fixed := vampire.onlyFacts.get (← getOptions)
  if !fixed then
    if let some proof ← proveSelectedConstructorClash? target facts then return some proof
  if let some proof ← proveBySelectedSubstitution? target facts then return some proof
  if fixed then
    if let some pf ← withoutModifyingState (proveSelectedRewriting? target facts) then return some pf
    return ← reverseSelected? target facts
  proveConstructorEquivalence? target

private def withDirectBudget (action : MetaM (Option Expr)) : MetaM (Option Expr) := do
  let budget ← SearchBudget.create (vampire.directProofHeartbeats.get (← getOptions))
  tryCatchRuntimeEx
    (do return (← budget.run action).getD none)
    fun error => do
      -- A selected equation can expand its own left side. Simp tags
      -- recursion failures wrapped in a nested error. The optional pass
      -- has already restored its state, so the ATP can use the original
      -- premises. Keep cancellation and other runtime errors intact.
      if error.isInterrupt || !(error.isMaxRecDepth ||
          error.toMessageData.hasTag (· == `nested.runtime.maxRecDepth)) then
        throw error
      trace[vampire] "Direct proof reached the recursion limit, continuing with export"
      return none

/-- Optional direct closure shares one budget across reflexivity, applications,
premise discharge and structural handlers. Exhaustion leaves the main route
the original goal and facts, with no speculative assignments. -/
def proveWithoutTranslation? (target : Expr) (facts : Array Lemma) : MetaM (Option Expr) :=
  withDirectBudget do
    if let some proof ← proveWithoutTranslationCore target facts then return some proof
    if facts.size > 24 then return none
    GoalPreparation.provePointwise? target (proveWithoutTranslationCore · facts)

/-- Try short chains of the original selected rules. Every application gets
fresh universe levels. Only hypotheses introduced inside the current branch
can augment the input list. Do not query the library or try to synthesize
arbitrary remaining goals as instances. -/
def proveBySelectedRules? (target : Expr) (facts : Array Lemma) : MetaM (Option Expr) := do
  if facts.isEmpty || facts.size > 24 then return none
  let budget ← SearchBudget.create 250
  return (← budget.run <| withoutModifyingState <| withNewMCtxDepth do
    let before ← getLCtx
    let goal ← mkFreshExprMVar target .syntheticOpaque
    let resolve (g : MVarId) : MetaM (Meta.Iterator (List MVarId)) := g.withContext do
      let mut rules := facts.toList
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && !before.contains decl.fvarId && (← isProp decl.type) then
          rules := ⟨⟨decl.toExpr, decl.type, .leaf "introduced"⟩, #[]⟩ :: rules
      pure <| (← Meta.Iterator.ofList rules).filterMapM fun fact => g.withContext <| observing? do
        let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
        g.apply (fact.instantiateLevelParamsArray levels).proof
    let discharge (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
      let type ← instantiateMVars (← g.getType)
      unless ← isProp type do failure
      -- A constructor of an arbitrary user-defined proposition is another
      -- rule. It has to occur in the selected facts like any other theorem.
      if [``True, ``And, ``Iff, ``Exists, ``Eq, ``HEq].any (type.isAppOf ·) then
        if let some gs ← observing? (g.constructor { newGoals := .all }) then return some gs
      return some [(← g.intro1P).2]
    -- Five proof steps plus the final check for an empty list of goals.
    let some gs ← observing? (Lean.Meta.Tactic.Backtrack.backtrack { maxDepth := 6, discharge }
        `Meta.Tactic.solveByElim resolve [goal.mvarId!]) | return none
    unless gs.isEmpty do return none
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry then return none
    check proof
    return some proof).getD none

/-- Use the same definition bodies on both sides before simplifying with the
selected propositions. In particular a composition law can match the goal
once its pointwise definition has been exposed. No global simp set or
unselected equation hypotheses are available to the discharger. -/
def proveBySelectedPlan? (target : Expr) (facts : Array Lemma) (plan : UnfoldingPlan.Plan := {}) :
    MetaM (Option Expr) :=
    withDirectBudget <| withoutModifyingState <| withNewMCtxDepth do
  if facts.isEmpty || facts.size > 16 then return none
  let planned := (← plan.resolve (#[(target, .local)] ++ facts.map fun l => (l.type, .premise))).selected
  if planned.isEmpty then return none
  let unfolded ← UnfoldingPlan.apply planned target
  let some rules ← selectedRules? facts 16 planned | return none
  let ctx ← Simp.mkContext { maxSteps := 512, zetaDelta := false } #[rules]
  let candidate ← mkFreshExprMVar unfolded .syntheticOpaque
  if let some g := (← simpTarget candidate.mvarId! ctx (discharge? := some dischargeSelected)).1 then
    try g.refl
    catch _ => return none
  let proof ← instantiateMVars candidate
  if proof.hasMVar || proof.hasSorry then return none
  let env ← getEnv
  let lctx ← getLCtx
  let .ok actual := Kernel.check env lctx proof | return none
  unless Kernel.isDefEqGuarded env lctx actual target do return none
  return some proof

end VampireHammer.Export.Internal
