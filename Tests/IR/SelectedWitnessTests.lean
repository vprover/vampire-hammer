import VampireHammer
import VampireHammer.IR.ConsequenceProjection

open Lean Meta Lean.Elab.Tactic VampireHammer.IR

namespace SelectedWitnessTests

set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.directProof false

def HasPair {α : Type} (P Q : α → Prop) : Prop := ∃ x, P x ∧ Q x

-- The carrier need not be inhabited before the hypothesis is supplied.
-- Both properties have to refer to the very same value.
example {α : Type} (P Q : α → Prop) (h : HasPair P Q)
    (R : Prop) (e : ∀ x, P x → Q x → R) : R := by
  run_tac
    let proof := mkFVar (← getFVarId (mkIdent `h))
    let source : Source := { name := `h, statement := ← inferType proof, proof? := some proof }
    let (facts, values) ← ConsequenceProjection.witnesses #[source]
    unless facts.size == 2 && values.size == 1 do throwError "expected two facts for a shared witness"
    for fact in facts do
      let some pf := fact.proof? | throwError "no evidence"
      check pf
      unless ← isDefEq (← inferType pf) fact.statement do throwError "bad evidence"
      unless ← isDefEq fact.statement.appArg! values[0]! do throwError "different witness"
    let (extra, witnesses) ← ConsequenceProjection.witnesses #[{source with role := .negatedConjecture}]
    unless extra.isEmpty && witnesses.isEmpty do throwError "negative goal was used"
    let (unsupported, _) ← ConsequenceProjection.witnesses #[{source with proof? := none}]
    unless unsupported.isEmpty do throwError "a witness was invented without a proof"
  fail_if_success vampire only [e]
  vampire only [h, e]

-- One atomic property alone can stay in the original existential.
example {α : Type} (P : α → Prop) (h : ∃ x, P x) : ∃ x, P x := by
  run_tac
    let proof := mkFVar (← getFVarId (mkIdent `h))
    let source : Source := { name := `h, statement := ← inferType proof, proof? := some proof }
    let (facts, values) ← ConsequenceProjection.witnesses #[source]
    unless facts.isEmpty && values.isEmpty do throwError "unexpected singleton projection"
  exact h

end SelectedWitnessTests
