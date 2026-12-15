import Mathlib.Logic.Equiv.Defs
import VampireHammer.Export.DataWitnesses

open Lean Meta Elab VampireHammer

private structure InputBox where
  value : Nat

private structure OutputBox where
  value : Nat

private structure OtherBox where
  value : Nat

private structure RenamedMaps where
  restore : InputBox → OutputBox
  proofField : InputBox → True
  scalar : InputBox → Nat
  unrelated : InputBox → OtherBox

private theorem atOutput (x : OutputBox) : x.value = x.value := rfl

private def checkWitness (type expected : TSyntax `term) : Term.TermElabM Unit := do
  let declaration ← instantiateMVars (← Term.elabTerm (← `(∀ (value : $type) (localInput : InputBox), $expected)) none)
  forallBoundedTelescope declaration (some 2) fun xs desired => do
    let value := xs[0]!
    let witness : Export.DataWitnesses.Witness := {
      value
      type := ← inferType value
      params := #[]
      label := "bundled test" }
    let premise := mkConst ``atOutput
    let lem : Lemma := ⟨⟨premise, ← inferType premise, .leaf "atOutput"⟩, #[]⟩
    let facts ← Export.DataWitnesses.instantiate #[lem] #[witness] #[desired]
    let #[fact] := facts | throwError "expected exactly one suitable function projection"
    Meta.check fact.proof
    unless ← isDefEq fact.type desired do
      throwError "metadata-based projection did not produce the expected witness: {fact.type}"

run_meta Term.TermElabM.run' do
  checkWitness (← `(OutputBox ≃ InputBox))
    (← `((value.symm localInput).value = (value.symm localInput).value))
  checkWitness (← `(RenamedMaps))
    (← `((value.restore localInput).value = (value.restore localInput).value))
