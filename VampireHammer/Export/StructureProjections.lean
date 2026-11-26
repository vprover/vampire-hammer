import VampireHammer.Lemma

/-! Extensionality of structures: certify that the data fields determine a
structure value. -/

namespace VampireHammer.Export.StructureProjections

open Lean Meta

/-- Try to certify that the selected fields determine a structure value.
Constructor cases and equality substitution let Lean account for proof
irrelevance. Missing or dependent data fields simply prevent certification. -/
def proveExtensionality? (type : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let goal ← mkFreshExprMVar type .syntheticOpaque
    let (variables, remaining) ← goal.mvarId!.introN 2
    let #[left, right] := variables | throwError "expected two structure values"
    withTransparency .all do
      for first in ← remaining.cases left do
        for second in ← first.mvarId.cases right do
          let (_, branch) ← second.mvarId.intros
          if let some branch ← branch.substEqs then branch.refl
    let proof ← instantiateMVars goal
    if ← (pure proof.hasMVar <||> (do return !(← isTypeCorrect proof))) then
      throwError "incomplete structure extensionality certificate"
    return some proof
  catch _ =>
    saved.restore
    return none

end VampireHammer.Export.StructureProjections
