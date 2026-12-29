import Lean
import VampireHammer.Options
import VampireHammer.UnfoldingPlan.Sources

/-!
# Goal preparation

Before a goal is refuted, its leading binders become local hypotheses: head
definitions are unfolded where that exposes a binder, the binders are
introduced, and function equality becomes pointwise equality. Introduced
elements can be the only evidence that a domain is inhabited. Both routes use
it.
-/

register_option vampire.exposeGoalBinders : Bool := {
  defValue := true
  descr := "Expose definitionally hidden universal binders before negating the goal"
}

namespace VampireHammer.GoalPreparation

open Lean Meta

/-- Decide where to stop before introducing binders. A property alias may
expose a selected predicate or comparison partway through its definition
chain. Check that boundary before reducing the rest of the chain. -/
private def prepareHead (goal : MVarId) (plan : UnfoldingPlan.Plan) :
    MetaM (MVarId × UnfoldingPlan.Plan × Bool) := goal.withContext do
  let stated := (← instantiateMVars (← goal.getType)).consumeMData
  if let some kept ← plan.stopAt? stated then return (goal, kept, true)
  let original ← withTransparency .instances <| whnf stated
  let target ← if vampire.exposeGoalBinders.get (← getOptions) then whnfD original else pure original
  -- Keep scalar predicates in their original form.
  unless target.isForall do return (goal, plan, false)
  let mut plan := plan
  if original.isForall then
    -- An inline class field may expose binders at instance transparency.
    if let .const name _ := stated.getAppFn then
      if (← getProjectionFnInfo? name).any (·.fromClass) then plan := plan.recordOpening name
  else
    let mut cursor := original
    for _ in [:32] do
      if cursor != stated then
        if let some kept ← plan.stopAt? cursor then
          return (← goal.replaceTargetDefEq cursor, kept, true)
      let .const name _ := cursor.getAppFn | break
      let some (.defnInfo _) := (← getEnv).find? name | break
      let some body ← unfoldDefinition? cursor (ignoreTransparency := true) | break
      plan := plan.recordOpening name
      let body := body.consumeMData.headBeta
      let next ← withTransparency .instances <| whnf body
      if next != body then
        if let some kept ← plan.stopAt? body then
          return (← goal.replaceTargetDefEq body, kept, true)
      cursor := next
      if cursor.isForall then break
  return (← goal.replaceTargetDefEq target, plan, false)

/-- Reduce function equality to pointwise equality before entering first-order
logic. Each extensionality step is justified by Lean's `funext`, and its
arguments become ordinary local elements, even when their type can be empty.
Repeated steps also handle curried and dependent function equality. -/
def introduceFirstOrderGoal (initial : MVarId) (plan : UnfoldingPlan.Plan := {}) :
    MetaM (Array FVarId × MVarId × UnfoldingPlan.Plan) := do
  let mut goal := initial
  let mut binders := #[]
  let mut plan := plan
  for _ in [:32] do
    let (nextGoal, nextPlan, stop) ← prepareHead goal plan
    if stop then return (binders, nextGoal, nextPlan)
    goal := nextGoal
    plan := nextPlan
    let (introduced, body) ← goal.intros
    binders := binders ++ introduced
    goal := body
    -- Introducing a literal binder can expose another property definition.
    -- Inspect the resulting head before deciding that preparation is done.
    if !introduced.isEmpty then continue
    let functionEquality ← goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      let some (type, _, _) := target.eq? | return false
      if ← isProp type then return false
      -- Only a function type up to reducible unfolding: a carrier defined as
      -- one (`Matrix n n k`) has its own operations and laws, which the
      -- pointwise goal would bypass (`(A * B) i j` unfolds to a sum).
      return (← whnfR type).isForall
    unless functionEquality do return (binders, goal, plan)
    let [pointwise] ← goal.withContext <| goal.apply (← mkConstWithFreshMVarLevels ``funext)
      | throwError "Function extensionality did not produce a single pointwise goal"
    goal := pointwise
  return (binders, goal, plan)

private def closePointwise (goal : MVarId) (solve : Expr → MetaM (Option Expr)) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  if let some proof ← solve target then
    goal.assign proof
    return true
  return false

private def pointwiseCore (target : Expr) (solve : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let candidate ← mkFreshExprMVar target .syntheticOpaque
  let mut goal := candidate.mvarId!
  for _ in [:4] do
    let some next ← goal.withContext (do
      let some (ty, _, _) := (← instantiateMVars (← goal.getType)).eq? | return none
      if (← isProp ty) || !(← whnfD ty).isForall then return none
      let [point] ← goal.apply (← mkConstWithFreshMVarLevels ``funext) | return none
      return some (← point.intro1P).2) | break
    goal := next
  if goal == candidate.mvarId! then return none
  let closed ← goal.withContext do
    let some (ty, l, r) := (← instantiateMVars (← goal.getType)).eq? | return false
    if ty != mkSort .zero then return ← closePointwise goal solve
    let [iff] ← goal.apply (mkConst ``propext) | return false
    -- Predicate equality can follow from a selected equivalence in
    -- either direction, including beneath a negation.
    let close (g : MVarId) : MetaM Bool := do
      if ← closePointwise g solve then return true
      let [symm] ← g.apply (mkConst ``Iff.symm) | return false
      closePointwise symm solve
    let saved ← saveState
    if ← close iff then return true
    saved.restore
    if let some [sub] ← observing? (iff.apply (mkConst ``not_congr)) then
      if ← close sub then return true
    saved.restore
    let reduced := mkApp2 (mkConst ``Iff) (← whnfD l) (← whnfD r)
    if reduced == (← instantiateMVars (← iff.getType)) then return false
    close (← iff.replaceTargetDefEq reduced)
  unless closed do return none
  let proof ← instantiateMVars candidate
  if proof.hasMVar || proof.hasSorry || !(← isDefEq (← inferType proof) target) then return none
  check proof
  return some proof

/-- Some carriers are definitionally function types, yet their operations and
laws are most useful on the carrier itself. Only open them on a speculative
proof branch. The caller supplies the same selected source facts at every
point, without changing the problem if this branch fails. -/
def provePointwise? (target : Expr) (solve : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let some (ty, _, _) := target.eq? | return none
  unless ty.getAppFn.isConst do return none
  let budget ← Export.SearchBudget.create 600
  return (← budget.run <| withoutModifyingState <| withNewMCtxDepth do
    unless (← whnfD ty).isForall do return none
    pointwiseCore target solve).getD none

end VampireHammer.GoalPreparation
