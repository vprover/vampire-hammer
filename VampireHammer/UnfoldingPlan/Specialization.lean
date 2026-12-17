import VampireHammer.UnfoldingPlan
import VampireHammer.Export.SearchBudget

/-! Align higher-order arguments across selected statements before reification.

If one supplied theorem concludes `P f` and another assumes `P g`, the
shared proposition can determine both functions. An application of the
second theorem can then reduce to the goal. Keep the two assertions
separate, including every proof obligation of each one. -/

namespace VampireHammer.UnfoldingPlan

open Lean Meta Export

private structure OpenRule where
  source : Lemma
  args : Array Expr
  binders : Array BinderInfo
  body : Expr

private def openRule (source : Lemma) : MetaM OpenRule := do
  let levels ← source.params.mapM fun _ => mkFreshLevelMVar
  let source := source.instantiateLevelParamsArray levels
  let (args, binders, body) ← forallMetaTelescope source.type
  return { source, args, binders, body }

/-- Match a data parameter of a supplied theorem to a unique local record.
This only instantiates the theorem in hand. No other fields are projected. -/
private def OpenRule.matchData (rule : OpenRule) (records : Array LocalDecl)
    (classes : Bool) : MetaM Bool := do
  let mut changed := false
  for (arg, bi) in rule.args.zip rule.binders do
    if bi.isInstImplicit != classes then continue
    let arg ← instantiateMVars arg
    unless arg.isMVar do continue
    let domain ← instantiateMVars (← inferType arg)
    let .const head _ := domain.getAppFn | continue
    unless isStructure (← getEnv) head && !(← isProp domain) do continue
    -- A record indexed by a function fixes that function in the
    -- statement. An ordinary value such as a subgroup is a variable
    -- for Vampire to instantiate, even if only one occurs locally.
    unless bi.isInstImplicit || (← SourceNormalization.hasHigherOrderArgument domain) do continue
    let mut found := none
    for r in records do
      unless r.type.isAppOf head && (!bi.isInstImplicit || r.binderInfo.isInstImplicit) do continue
      unless ← withoutModifyingState <| withTransparency .instances (isDefEq domain r.type) do continue
      if found.isSome then
        found := none
        break
      found := some r.toExpr
    if let some value := found then
      if ← withTransparency .instances (isDefEq arg value) then changed := true
  return changed

/-- A selected local predicate can fix the function and its domain
before the two supplied statements are compared. Match only the type,
leaving the proof argument as a guard for Vampire. -/
private def OpenRule.matchLocalPredicate (rule : OpenRule) (localTypes : Array Expr) :
    MetaM Unit := do
  for arg in rule.args do
    let domain ← instantiateMVars (← inferType arg)
    let some head := domain.getAppFn.constName? | continue
    if !domain.hasMVar || SourceNormalization.logicalHeads.contains head then continue
    let #[localType] := localTypes.filter (·.isAppOf head) | continue
    unless (← isProp domain) && (← SourceNormalization.hasHigherOrderArgument domain) do continue
    let _ ← withTransparency .instances (isDefEq domain localType)

/-- If the supplied rule's conclusion is definitionally the goal, use
the goal's spelling. Preserve every antecedent. In particular a membership
in a set comprehension can be the inequality present in the context. -/
private def alignStatement (type target : Expr) (localTypes : Array Expr) : MetaM Expr := do
  let mut domains := #[]
  let mut rest := type
  while let .forallE _ domain body _ := rest do
    if body.hasLooseBVar 0 || !(← isProp domain) then return type
    let mut view := domain
    for t in localTypes do
      if ← withNewMCtxDepth (isDefEq domain t) then
        view := t
        break
    domains := domains.push view
    rest := body
  let mut result := target
  for domain in domains.reverse do result := ← mkArrow domain result
  return result

/-- Abstract all unassigned parameters of this premise. A specialized
assertion has exactly one source and cannot apply a second proof. -/
private def OpenRule.close? (rule : OpenRule) (label : String)
    (view? : Option (Expr × Array Expr) := none) : MetaM (Option Lemma) := do
  let closed ← abstractMVars (mkAppN rule.source.proof rule.args) (levels := false)
  let proof := closed.expr
  if proof.hasMVar || proof.hasSorry then return none
  check proof
  let original ← inferType proof
  let type ← match view? with
    | none => pure original
    | some (target, localTypes) => alignStatement original target localTypes
  if type.hasMVar || type.sizeWithoutSharing > rule.source.type.sizeWithoutSharing + maxGrowth ||
      !(← isDefEq original type) then return none
  let deriv := DTr.node s!"specialized {label}" #[rule.source.deriv]
  return some (← SourceNormalization.normalizeLemma ⟨⟨proof, type, deriv⟩, #[]⟩)

private def recordInstance? (source : Lemma) (records : Array LocalDecl) :
    MetaM (Option Lemma) := withoutModifyingState <| withNewMCtxDepth do
  let rule ← openRule source
  unless ← rule.matchData records false do return none
  -- The record fixes its carriers, which can disambiguate inherited
  -- dictionaries occurring earlier in the telescope.
  let _ ← rule.matchData records true
  rule.close? "at local record"

private def matchesSubterm (body goal : Expr) : MetaM Bool := do
  if let some (l, r) := body.iff? then
    let some (a, b) := goal.iff? | return false
    for (side, t) in #[(l, a), (r, b)] do
      let side ← instantiateMVars side
      if side.isApp && side.getAppFn == t.getAppFn &&
          (← withTransparency .instances (isDefEq side t)) then return true
    return false
  let some (_, lhs, rhs) := body.eq? | return false
  let some (_, a, b) := goal.eq? | return false
  for side in #[lhs, rhs] do
    let side ← instantiateMVars side
    unless side.isApp do continue
    for t in #[a, b] ++ a.getAppArgs ++ b.getAppArgs do
      if t.isApp && side.getAppFn == t.getAppFn &&
          (← withTransparency .instances (isDefEq side t)) then return true
  return false

private def sharedInstances? (fact rule : Lemma) (guardIndex : Nat) (target : Expr)
    (records : Array LocalDecl) (localTypes : Array Expr) : MetaM (Option (Lemma × Lemma)) :=
    withoutModifyingState <| withNewMCtxDepth do
  let a ← openRule fact
  let b ← openRule rule
  let some guard := b.args[guardIndex]? | return none
  unless ← isProof guard do return none
  let domain ← inferType guard
  unless ← SourceNormalization.hasHigherOrderArgument domain do return none
  a.matchLocalPredicate localTypes
  -- The predicate can itself determine an inherited instance, including
  -- a dual order. Matching a local dictionary first can fix the wrong order.
  unless ← isDefEq a.body domain do return none
  let _ ← a.matchData records true
  let _ ← b.matchData records true
  let saved ← saveState
  let exact ← isDefEq b.body target
  unless exact do
    saved.restore
    unless ← matchesSubterm b.body target do return none
  if !(← instantiateMVars guard).isMVar then return none
  -- Read the common predicate back from the rule. In particular,
  -- `id` and `fun x => x` need a single spelling in the exported problem.
  let shared ← instantiateMVars domain
  if shared.hasMVar then return none
  let some given ← a.close? "shared premise" (some (shared, localTypes)) | return none
  let view := if exact then some (target, #[shared] ++ localTypes) else none
  let some implication ← b.close? "shared rule" view
    | return none
  return some (given, implication)

/-- Only inspect heads of supplied theorem statements. Avoid opening
telescopes when no predicate or local record is shared. -/
private def domains (type : Expr) : Array (Nat × Name × BinderInfo) := Id.run do
  let mut t := type
  let mut result := #[]
  for i in [:24] do
    let .forallE _ d b bi := t | break
    if let .const head _ := d.getAppFn then
      if !SourceNormalization.logicalHeads.contains head then result := result.push (i, head, bi)
    t := b
  return result

/-- In a local equation `∀ i, op M i = op N i`, a selected rule for
`op` can return a function behind a forwarding definition. Only expose
that side if no other selected fact uses the wrapper as an interface. -/
private def forwardedEquation? (lemma : Lemma) (facts : Array Lemma) :
    MetaM (Option Lemma) := withoutModifyingState <| withNewMCtxDepth do
  let some (type, lhs, rhs) := lemma.type.getForallBody.eq? | return none
  unless type.isForall do return none
  for (op, wrapper, reverse) in #[(lhs, rhs, false), (rhs, lhs, true)] do
    let some head := op.getAppFn.constName? | continue
    let some name := wrapper.getAppFn.constName? | continue
    if head == name || !wrapper.getAppArgs.all (·.isBVar) then continue
    unless facts.any fun f =>
        side f.deriv == .local && f.type.isForall &&
          f.type.getForallBody.eq?.any (fun (_, a, b) => a.isAppOf head && b.isAppOf head) do continue
    if facts.any (fun f => f.type != lemma.type && (f.type.find? (·.isConstOf name)).isSome) then
      continue
    return ← forallTelescope lemma.type fun xs body => do
      let some (_, a, b) := body.eq? | return none
      let some view ← forwardedFunction? (if reverse then a else b) | return none
      let equation ← if reverse then mkEq view b else mkEq a view
      let type ← mkForallFVars xs equation
      unless ← isDefEq lemma.type type do return none
      let proof := FactReporting.markUnfolded #[name] type (← mkExpectedTypeHint lemma.proof type)
      let deriv := DTr.node s!"forwarded {name}" #[lemma.deriv]
      return some { lemma with proof, type, deriv }
  return none

/-- The focused collection can already have replaced a hint with its
goal instance. The label for discovered bridges is different. -/
private def selectedSource (lemma : Lemma) : Bool :=
  match lemma.deriv with
  | .leaf label => label.startsWith "❰" || label.startsWith "specialized "
  | deriv => side deriv == .premise

/-- Choose small instances for the focused input. General statements
remain available in the wide retry. -/
def Plan.specialize (plan : Plan) (lemmas : Array Lemma) (target : Expr) :
    MetaM (Plan × Array Lemma) := do
  let plan := { plan with shared := #[] }
  let selected := (Array.range lemmas.size).filter (fun i => selectedSource lemmas[i]!)
  if selected.isEmpty || selected.size > 12 || target.hasMVar then return (plan, lemmas)
  let records := (← getLCtx).decls.toArray.filterMap fun d => do
    let decl ← d
    guard (!decl.isImplementationDetail && !decl.isLet && decl.type.isApp)
    return decl
  let budget ← SearchBudget.create 1200
  let mut result := lemmas
  for i in selected do
    if ← budget.exhausted then break
    let fact := lemmas[i]!
    if target.isAppOf ``Eq && fact.type.getForallBody.isAppOf ``Eq then
      if let some (some equation) ← budget.run (forwardedEquation? fact lemmas) then
        result := result.set! i equation
        continue
    unless (domains fact.type).any (fun (_, head, bi) =>
        !bi.isInstImplicit && records.any (·.type.isAppOf head)) do continue
    if let some (some instance_) ← budget.run (recordInstance? fact records) then
      result := result.set! i instance_
  let localTypes := (lemmas.filterMap fun l => do
    let .leaf label := l.deriv | none
    if label.startsWith "lctxLem " then some l.type else none).extract 0 16
  -- A fixed parameter can propagate once more, e.g. from membership
  -- through a neighborhood basis to the original filter basis.
  let rec propagate (facts : Array Lemma) (available rules : Array Nat)
      (goal : Expr) (fuel : Nat) : MetaM (Array Lemma) := do
    let fuel + 1 := fuel | return facts
    for i in rules do
      if ← budget.exhausted then break
      for (index, head, bi) in domains facts[i]!.type do
        if bi.isInstImplicit || plan.explicit.contains head then continue
        for j in available do
          if i == j || !(facts[j]!.type.getForallBody.isAppOf head) then continue
          let some (some (given, implication)) ← budget.run
              (sharedInstances? facts[j]! facts[i]! index goal records localTypes) | continue
          trace[vampire.unfold] "Shared {head} between {given.deriv} and {implication.deriv}"
          let facts := (facts.set! i implication).set! j given
          let next := given.type.getForallBody
          if next.hasLooseBVars then return facts
          return ← propagate facts (available.erase i) #[j] next fuel
    return facts
  let facts ← propagate result selected selected target 2
  let changed := selected.filter (fun i => facts[i]!.deriv != result[i]!.deriv)
  let shared := if changed.any (fun i => facts[i]!.type.getForallBody == target) then
      changed.map (fun i => facts[i]!.deriv)
    else #[]
  return ({ plan with shared }, facts)

end VampireHammer.UnfoldingPlan
