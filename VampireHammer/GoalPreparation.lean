import Lean
import VampireHammer.Options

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

/-- Reduce function equality to pointwise equality before entering first-order
logic. Each extensionality step is justified by Lean's `funext`, and its
arguments become ordinary local elements, even when their type can be empty.
Repeated steps also handle curried and dependent function equality. -/
def introduceFirstOrderGoal (initial : MVarId) (folded : Array Name := #[]) :
    MetaM (Array FVarId × MVarId × Array Name) := do
  let mut goal := initial
  let mut binders := #[]
  let mut exposedDefinitions := #[]
  -- Head unfolding only changes the target when it exposes a binder. This
  -- leaves scalar predicates opaque and introduces actual local witnesses,
  -- rather than assuming that a quantified domain is inhabited.
  for _ in [:32] do
    let (nextGoal, definitions) ← goal.withContext do
      let stated ← instantiateMVars (← goal.getType)
      -- A premise concluding this very head can only match the folded goal.
      if let .const name _ := stated.getAppFn then
        if folded.contains name then return (goal, #[])
      let original ← withTransparency .instances <| whnf stated
      let transparency := if vampire.exposeGoalBinders.get (← getOptions) then
        TransparencyMode.default else TransparencyMode.instances
      let target ← withTransparency transparency <| whnf original
      let mut definitions := #[]
      -- An operation whose instance field is written inline, such as `≤` of
      -- `SimpleGraph`, is opened by instance reduction alone.
      if let .const name _ := stated.getAppFn then
        if original.isForall && !stated.isForall then
          if let some info ← getProjectionFnInfo? name then
            if info.fromClass then definitions := definitions.push name
      if target.isForall && !original.isForall then
        -- Remember the definition chain so source facts using the same
        -- property can also expose its binders. Otherwise the negated body
        -- can become disconnected from an opaque positive hypothesis.
        let mut cursor := original
        for _ in [:32] do
          let .const name _ := cursor.getAppFn | break
          let some (.defnInfo _) := (← getEnv).find? name | break
          let some body ← unfoldDefinition? cursor (ignoreTransparency := true) | break
          definitions := definitions.push name
          cursor ← withTransparency .instances <| whnf body
          if cursor.isForall then break
      let next ← if target.isForall then goal.replaceTargetDefEq target else pure goal
      return (next, definitions)
    goal := nextGoal
    for name in definitions do
      unless exposedDefinitions.contains name do exposedDefinitions := exposedDefinitions.push name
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
    unless functionEquality do return (binders, goal, exposedDefinitions)
    let [pointwise] ← goal.withContext <| goal.apply (← mkConstWithFreshMVarLevels ``funext)
      | throwError "Function extensionality did not produce a single pointwise goal"
    goal := pointwise
  return (binders, goal, exposedDefinitions)


end VampireHammer.GoalPreparation
