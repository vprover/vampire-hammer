import VampireHammer.Export.SearchBudget

namespace VampireHammer.Export.ProjectionEvidence

open Lean Meta

private def fromReceiver? (f : Expr) : MetaM (Option Lemma) := do
  let .const projection _ := f.getAppFn | return none
  let some info ← getProjectionFnInfo? projection | return none
  unless f.getAppNumArgs == info.numParams + 1 do return none
  let receiver := f.appArg!
  let .const structureName _ := (← whnf (← inferType receiver)).getAppFn | return none
  let env ← getEnv
  let some structureInfo := getStructureInfo? env structureName | return none
  let .forallE _ domain result _ ← whnf (← inferType f) | return none
  if result.hasLooseBVars then return none
  withLocalDeclD `x domain fun x => withLocalDeclD `y domain fun y => do
    let premise ← mkEq (mkApp f x) (mkApp f y)
    let conclusion ← mkEq x y
    let expected ← mkForallFVars #[x, y] (← mkArrow premise conclusion)
    for i in [:min 16 structureInfo.fieldNames.size] do
      let field := structureInfo.fieldNames[i]!
      let evidence? ← try withNewMCtxDepth do
        let proof ← mkProjection receiver field
        let type ← inferType proof
        unless ← isProp type do return none
        unless ← isDefEq type expected do return none
        let proof ← withLocalDeclD `h premise fun h =>
          mkLambdaFVars #[x, y, h] (mkAppN proof #[x, y, h])
        let proof ← instantiateMVars proof
        if proof.hasMVar then return none
        check proof
        unless ← isDefEq (← inferType proof) expected do return none
        return some ⟨⟨proof, expected, .leaf s!"projection evidence injectivity of {f}"⟩, #[]⟩
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure none
      if evidence?.isSome then return evidence?
    return none

/-- Find a checked injectivity law for an observed, receiver-applied projection.
Only proof fields of that receiver are eligible. The law keeps the observed
spelling of the projection, even when its certificate unfolds it. -/
def injectivity? (f : Expr) : MetaM (Option Lemma) := do
  if f.hasMVar || f.hasLooseBVars then return none
  let budget ← SearchBudget.create 1000
  return (← budget.run <| withoutModifyingState <| fromReceiver? f).join

end VampireHammer.Export.ProjectionEvidence
