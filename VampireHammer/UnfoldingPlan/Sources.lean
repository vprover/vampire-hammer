import VampireHammer.UnfoldingPlan.Specialization
import VampireHammer.Options
import VampireHammer.Export.SearchBudget

/-! Goal preparation and checked source expansions for the unfolding plan.
Only statements are inspected before introducing the goal. All proof terms
are built from the actual selected collection, including on a reduced export. -/

namespace VampireHammer.UnfoldingPlan

open Lean Meta Export

private def maxApplications := 8

/-- Unfold a small wrapper when the operation it hides is named by a
selected rule. Inspect definition bodies, never open terms extracted
from under the selected theorem's binders. -/
def linkedWrapper? (target : Expr) (hints : Array Lemma) : MetaM (Option Name) := do
  let available (name : Name) (except? : Option Expr := none) :=
    hints.any fun h => except? != some h.type && (h.type.find? (·.isConstOf name)).isSome
  let body? (name : Name) : MetaM (Option Expr) := do
    let some (.defnInfo info) := (← getEnv).find? name | return none
    if (← getReducibilityStatus name) == .irreducible || !(← eligible name) then return none
    let body := info.value.getLambdaBody.consumeMData
    if body.sizeWithoutSharing > maxGrowth then return none
    return some body
  -- In x ∈ S ↔ y ∈ S a preimage exposes the map whose action the
  -- selected rules describe. Preserve S when a rule uses S directly.
  if target.isAppOfArity ``Iff 2 then
    let lhs := target.appFn!.appArg!
    let rhs := target.appArg!
    if lhs.isAppOfArity ``Membership.mem 5 && rhs.isAppOfArity ``Membership.mem 5 then
      let set := lhs.appFn!.appArg!
      if set == rhs.appFn!.appArg! then
        if let some name := set.getAppFn.constName? then
          unless available name do
            if let some body ← body? name then
              if body.isAppOfArity `Set.preimage 4 then
                let map := body.appFn!.appArg!
                if map.getAppFn.constName?.any (fun n => available n) then return some name
  -- A disjunction can leave one alternative opaque, even though a
  -- selected rule handles the common operation of both conditional arms.
  for hint in hints do
    let result := hint.type.getForallBody
    unless result.isAppOfArity ``Or 2 do continue
    for branch in result.getAppArgs do
      let some (_, lhs, rhs) := branch.eq? | continue
      for term in #[lhs, rhs] do
        let some name := term.getAppFn.constName? | continue
        if available name (some hint.type) || (target.find? (·.isConstOf name)).isSome then continue
        let some body ← body? name | continue
        unless body.isAppOfArity ``ite 5 do continue
        let some op := body.appArg!.getAppFn.constName? | continue
        if body.appFn!.appArg!.isAppOf op && available op (some hint.type) then return some name
  return none

/-- Realize equations before launching search workers. Restrict this to
recursive definitions from the current module at the head of an equality
operand. Never expand the recursor itself. -/
def recursiveGoalHead? (target : Expr) : MetaM (Option Name) := do
  let some (_, lhs, rhs) := target.eq? | return none
  let env ← getEnv
  for term in #[lhs, rhs] do
    unless term.isApp do continue
    let some name := term.getAppFn.constName? | continue
    if (env.getModuleIdxFor? name).isSome || !(← isRecursiveDefinition name) then continue
    if (← getReducibilityStatus name) == .irreducible then continue
    let some equations ← getEqnsFor? name | continue
    if !equations.isEmpty && equations.size ≤ 8 then return some name
  return none

/-- A curried relation lift can expose the same lift at the next argument.
Stop at a different predicate so that, for example, the final comparison
keeps the problem's order symbol. -/
private def openApplication (name : Name) (body : Expr) (fuel : Nat) : MetaM Expr := do
  let fuel + 1 := fuel | return body
  unless body.isAppOf name do return body
  let some (_, rhs) ← step? body | return body
  unless rhs.isForall && rhs.sizeWithoutSharing ≤ body.sizeWithoutSharing + maxGrowth do
    return body
  unless rhs.getForallBody.isAppOf name do return rhs
  forallTelescope rhs fun xs rest => do
    mkForallFVars xs (← openApplication name rest fuel)

/-- Cheap syntactic filter, shared by hint inspection and the source pass.
A curried lift can already be specialized and have no outer binders. -/
def applicationCandidate (type : Expr) : Bool := Id.run do
  let conclusion := type.getForallBody
  let .const head _ := conclusion.getAppFn | return false
  if SourceNormalization.logicalHeads.contains head then return false
  let args := conclusion.getAppArgs
  return !args.all (·.isBVar) && (type.isForall || args.any (·.isAppOf head))

/-- A selected local hypothesis may itself be a named universal property,
including a nullary proposition. Do not unfold arbitrary global theorems. -/
private def applicationSource (lemma : Lemma) : Bool :=
  applicationCandidate lemma.type ||
    (lemma.proof.isFVar && !lemma.type.isForall &&
      lemma.type.getAppFn.constName?.any (!SourceNormalization.logicalHeads.contains ·))

/-- Compile a quantified property of a fixed operator. Generic laws about
arbitrary predicates do not supply a first-order application. -/
private def application? (lemma : Lemma) : MetaM (Option Application) := do
  let conclusion := lemma.type.getForallBody
  let .const head _ := conclusion.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? head | return none
  if (← getProjectionFnInfo? head).isSome || (← getReducibilityStatus head) == .irreducible then
    return none
  forallTelescope lemma.type fun xs body => do
    let rhs ← openApplication head body 4
    unless rhs.isForall && rhs.sizeWithoutSharing ≤ body.sizeWithoutSharing + maxGrowth do
      return none
    return some { head, source := lemma.type, params := lemma.params
                  expanded := ← mkForallFVars xs rhs, nested := conclusion.getAppArgs.any (·.isAppOf head) }

/-- Inspect the selected hints. An explicit unfolding overrides the preference
for the predicate as stated. Keep the candidate implications for the export. -/
def forGoal (hints : Array Lemma) (explicit : Array Name := #[]) : MetaM Plan := do
  let mut folded := #[]
  let mut directConclusions := #[]
  let mut applications := #[]
  let options ← getOptions
  let align := vampire.irAlignDefinitions.get options && SourceNormalization.unfoldMode options != .perFact
  let budget ← SearchBudget.create 1000
  for hint in hints do
    let .const head _ := hint.type.getForallBody.getAppFn | continue
    if let some info ← getProjectionFnInfo? head then
      -- A selected lemma may already conclude the class operation on
      -- a compound operand. Opening the goal can lose that operand.
      if align && info.fromClass && hint.proof.isConst && !hint.type.hasMVar &&
          applicationCandidate hint.type && directConclusions.size < maxApplications then
        directConclusions := directConclusions.push {
          head, source := hint.type, params := hint.params, expanded := hint.type, nested := false }
      continue
    unless (← getEnv).find? head |>.any (·.isDefinition) do continue
    -- Local properties can supply witnesses when their binders are exposed.
    if hint.proof.isConst && !explicit.contains head && !folded.contains head then
      folded := folded.push head
    unless align && applications.size < maxApplications && applicationSource hint &&
        !hint.type.hasMVar && !(← budget.exhausted) do continue
    if let some (some rule) ← budget.run (application? hint) then
      applications := applications.push rule
  return { explicit, folded, applications, directConclusions }

/-- A class projection can hide binders over an empty type. Stop there only
if the expanded rule actually concludes this comparison of fixed operators.
A generic reflexivity lemma alone must never block introduction. -/
def Plan.stopAt? (p : Plan) (goal : Expr) : MetaM (Option Plan) := do
  let .const head _ := goal.getAppFn | return none
  if p.explicit.contains head then return none
  if p.folded.contains head then return some p
  if p.applications.isEmpty && p.directConclusions.isEmpty then return none
  let some info ← getProjectionFnInfo? head | return none
  unless info.fromClass do return none
  let budget ← SearchBudget.create 300
  for rule in p.applications ++ p.directConclusions do
    let result := rule.expanded.getForallBody
    unless result.isAppOfArity head goal.getAppNumArgs do continue
    let mut matched := false
    for i in [info.numParams + 1:goal.getAppNumArgs] do
      let pattern := result.getArg! i
      let some op := pattern.getAppFn.constName? | continue
      if pattern.isApp && (goal.getArg! i).headBeta.isAppOf op then matched := true
    unless matched do continue
    let some (some key) ← budget.run (withoutModifyingState <| withNewMCtxDepth do
        let levels ← rule.params.mapM fun _ => mkFreshLevelMVar
        let expanded := rule.expanded.instantiateLevelParamsArray rule.params levels
        let (_, _, conclusion) ← forallMetaTelescope expanded
        unless ← withTransparency .instances (isDefEq conclusion goal) do return none
        return some (((← step? goal).map Prod.fst).getD head)) | continue
    trace[vampire.unfold] "Keeping {head} for the application of {rule.head}: {goal}"
    if rule.head == head then return some p
    return some { p with comparison? := some { projection := head, key, rule } }
  return none

/-- Match the operator of a curried lift before unfolding its arguments.
The occurrence of `prod G _ N _` fixes *both* carriers at once. Matching
the individual order relations first also generates unrelated pairs. -/
private def atObservedOperator? (rule : Lemma) (template : Application) (facts : Array Lemma) :
    MetaM (Option Lemma) := withoutModifyingState <| withNewMCtxDepth do
  let levels ← rule.params.mapM fun _ => mkFreshLevelMVar
  let expanded := template.expanded.instantiateLevelParamsArray rule.params levels
  let rule := rule.instantiateLevelParamsArray levels
  -- The user may already have unfolded the conclusion. The template's
  -- original binders still describe the operator to match in that case.
  let (args, _, body) ← forallMetaTelescope (template.source.instantiateLevelParamsArray template.params levels)
  for op in body.getAppArgs do
    let some head := op.getAppFn.constName? | continue
    unless op.hasMVar && op.isApp do continue
    let matchesOp (e : Expr) := e.isAppOfArity head op.getAppNumArgs &&
      !e.hasLooseBVars && !e.hasMVar
    let locals := facts.filter (fun fact => side fact.deriv == .local)
    let some seen := locals.findSome? (·.type.find? matchesOp) | continue
    -- If several instances occur, leave the choice to the regular grounding pass.
    if locals.any (fun l => (l.type.find? (fun e => matchesOp e && e != seen)).isSome) then
      continue
    let instance? ← withoutModifyingState do
      unless ← withTransparency .instances (isDefEq op seen) do return none
      let proof ← instantiateMVars (mkAppN rule.proof args)
      if proof.hasMVar || proof.hasSorry then return none
      check proof
      let type ← instantiateMVars (← instantiateForall expanded args)
      if type.hasMVar then return none
      return some {rule with proof, type}
    if instance?.isSome then return instance?
  return none

/-- Materialize implications in the selected vocabulary. Specialize a
curried operator only at an unambiguous occurrence in the local problem. -/
private def Plan.collectApplications (p : Plan) (lemmas : Array Lemma) (limit : Nat) (focused : Bool) :
    MetaM (Plan × Array Lemma × Array Lemma) := do
  let mut rules := #[]
  let mut replaced := #[]
  let mut comparison? := none
  let budget ← SearchBudget.create 4000
  for lemma in lemmas do
    if rules.size >= limit || (← budget.exhausted) then break
    unless applicationSource lemma do continue
    let template? := p.applications.find? fun a =>
      a.params == lemma.params && (a.source == lemma.type ||
        (p.explicit.contains a.head && a.expanded == lemma.type))
    let some template ← (match template? with
      | some t => pure (some t)
      | none => do pure (← budget.run (application? lemma)).join) | continue
    let grounded ← if focused && template.nested then
        pure (← budget.run (atObservedOperator? lemma template lemmas)).join
      else pure none
    let source := grounded.getD { lemma with type := template.expanded }
    let type := source.type
    if lemmas.any (·.type == type) || rules.any (·.type == type) then continue
    let proof := FactReporting.markUnfolded #[template.head] type (← mkExpectedTypeHint source.proof type)
    let deriv := DTr.node s!"application of {template.head}" #[lemma.deriv]
    rules := rules.push ⟨⟨proof, type, deriv⟩, source.params⟩
    -- The actual collection can differ from the hints inspected before
    -- introduction. Only defer ground equations if the matched rule made it in.
    if let some matched := p.comparison? then
      if template.source == matched.rule.source && template.params == matched.rule.params then
        comparison? := some matched
    -- Keep the interface if any other statement still uses it.
    if focused && template.nested &&
        !lemmas.any (fun l => l.type != lemma.type && (l.type.find? (·.isConstOf template.head)).isSome) then
      replaced := replaced.push lemma.type
  let kept := if replaced.isEmpty then lemmas else lemmas.filter (!replaced.contains ·.type)
  return ({ p with comparison? }, kept, rules)

def applicationRules (lemmas : Array Lemma) (limit : Nat := maxApplications) : MetaM (Array Lemma) :=
  return (← Plan.collectApplications {} lemmas limit false).2.2

/-- Keep interface facts and supply the matching expanded forms when goal
preparation has exposed their binders. Never make a second negated goal.
In grind mode the remaining definitions use ground equations. -/
private def Plan.openedCopies (p : Plan) (lemmas : Array Lemma) (grind : Bool) :
    MetaM (Array Lemma) := do
  let names := if grind then p.opened else p.requested
  if names.isEmpty then return lemmas
  let mut expanded := #[]
  let budget ← SearchBudget.create 2000
  for lemma in lemmas do
    if (← budget.exhausted) || expanded.size >= maxApplications then break
    if grind then
      unless lemma.type.getForallBody.getAppFn.constName?.any names.contains do continue
    else
      unless (lemma.type.find? fun e => e.isConst && names.contains e.constName!).isSome do continue
    if let .leaf label := lemma.deriv then
      if label.startsWith "vampire required negated goal" then continue
    let some copy ← budget.run (do
      let type ← apply names lemma.type (constructors := false)
      SourceNormalization.normalizeLemma { lemma with type }) | continue
    if copy.type == lemma.type || copy.type.sizeWithoutSharing > lemma.type.sizeWithoutSharing + maxGrowth ||
        lemmas.any (·.type == copy.type) || expanded.any (·.type == copy.type) then continue
    let proof := FactReporting.markUnfolded names copy.type copy.proof
    expanded := expanded.push { copy with proof, deriv := .node "opened" #[lemma.deriv] }
  trace[vampire.unfold] "Added {expanded.size} expanded facts for {names}"
  return lemmas ++ expanded

/-- All routes, including fixed-premise and reduced exports, use the same
source decisions. This pass cannot discover new premises. -/
def Plan.sources (p : Plan) (lemmas : Array Lemma) (negation : Expr) (focused : Bool) :
    MetaM (Plan × Array Lemma) := do
  let options ← getOptions
  let mode := SourceNormalization.unfoldMode options
  let align := vampire.irAlignDefinitions.get options
  let p ← if mode == .grind && !align then pure p else do
    pure { p with nested := ← SourceNormalization.collectLogicalDefinitions negation p.preserved }
  let (p, lemmas) ← if focused && align && mode != .perFact then do
      match (← instantiateMVars negation).not? with
      | some target => p.specialize lemmas target
      | none => pure (p, lemmas)
    else pure (p, lemmas)
  let (p, lemmas) ← if align && mode != .perFact then do
      let (p, kept, rules) ← p.collectApplications lemmas maxApplications focused
      pure (p, kept ++ rules)
    else pure (p, lemmas)
  match mode with
  | .plan =>
    let p ← p.resolveLemmas lemmas
    return (p, ← applyToLemmas p.selected lemmas)
  | .grind => return (p, ← if align then p.openedCopies lemmas true else pure lemmas)
  | .perFact => return (p, ← p.openedCopies lemmas false)

end VampireHammer.UnfoldingPlan
