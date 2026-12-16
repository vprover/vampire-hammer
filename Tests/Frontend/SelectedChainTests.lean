import VampireHammer
namespace SelectedChainTests

set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.executable "missing-selected-chain-test-prover"
set_option vampire.timeLimit 1

opaque P : Prop
opaque Q : Prop
opaque R : Prop
opaque S : Prop
opaque U : Prop

example (a : P) (b : P → Q) (c : Q → R) (_deadEnd : U → S) (d : R → S) : S := by
  fail_if_success vampire only [b, c, _deadEnd, d]
  fail_if_success vampire only [a, b, c, _deadEnd, d] (directProof := false)
  fail_if_success vampire only [a, b, c, _deadEnd, d] (directProofHeartbeats := 0)
  vampire only [a, b, c, _deadEnd, d]

example (b : P → Q) (c : Q → R) (d : (P → R) → S) : S := by
  vampire only [b, c, d]

inductive Token : Prop where
  | make

example (b : Token → Q) (c : Q → R) (d : R → S) : S := by
  fail_if_success vampire only [b, c, d]
  vampire only [Token.make, b, c, d]

-- Both branches, including the two uses of a, fit the five-step limit.
example (a : P) (b : P → Q) (c : Q ∧ P → S) : S := by
  vampire only [a, b, c]

class Evidence : Prop where
  proof : U

axiom witness : Evidence
attribute [local instance] witness

-- An explicit proof obligation must be solved by an actual rule in this
-- search. A local instance of its type is available to the elaborator.
open Lean Meta Elab Tactic in
example (_rule : Evidence → S) : S := by
  run_tac withMainContext do
    let r ← getFVarFromUserName `_rule
    let fact : VampireHammer.Lemma := ⟨⟨r, ← inferType r, .leaf "selected"⟩, #[]⟩
    let target ← getMainTarget
    if (← VampireHammer.Export.Internal.proveBySelectedRules? target #[fact]).isSome then
      throwError "discharged an explicit proof obligation by instance synthesis"
    let selected : VampireHammer.Lemma :=
      ⟨⟨mkConst ``witness, mkConst ``Evidence, .leaf "selected"⟩, #[]⟩
    let some proof ← VampireHammer.Export.Internal.proveBySelectedRules? target #[fact, selected]
      | throwError "failed to use the selected witness"
    check proof
    unless ← isDefEq (← inferType proof) target do throwError "incorrect conclusion"
    closeMainGoal `selectedRule proof

end SelectedChainTests
