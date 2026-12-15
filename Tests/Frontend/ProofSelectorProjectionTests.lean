import Mathlib.Data.Part
import VampireHammer

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 3

-- Use the four premises of the original proof. The focused route needs an
-- existential consequence of `Part.get_mem` to replay the Vampire proof.
example : type_of% @Part.ne_none_iff := by
  intros
  vampire only [Part.eq_none_iff', Part.eq_some_iff, Part.some_ne_none, Part.get_mem]

example (P : Prop) (pick : P → Nat) (R : Nat → Prop)
    (fixture : ∀ h : P, R (pick h)) : P → ∃ w, R w := by
  vampire only [fixture]

-- A goal mentioning the accessor still gets its original selected premise.
example (P : Prop) (pick : P → Nat) (R : Nat → Prop)
    (fixture : ∀ h : P, R (pick h)) (h : P) : R (pick h) := by
  vampire only [fixture, h]

-- A vacuous selector premise for an empty type cannot yield a witness.
example (pick : False → Empty) (R : Empty → Prop) (_fixture : ∀ h : False, R (pick h)) :
    ¬ (∃ w, R w) := by
  fail_if_success
    have witness : ∃ w, R w := by vampire only [_fixture]
  exact fun ⟨w, _⟩ => w.elim

open Lean Meta Elab VampireHammer.IR

private class ProofFlag : Prop where
  ok : True

private def instanceData [ProofFlag] : Nat := 0

run_meta Term.TermElabM.run' do
  let declaration ← Term.elabTerm (← `(∀ (P : Prop) (pick : P → Nat) (R : Nat → Prop)
      (_ : ∀ h : P, R (pick h)) (H : P), R (pick H))) none
  forallBoundedTelescope (← instantiateMVars declaration) (some 5) fun xs observed => do
    let source : Source := { name := `select, statement := ← inferType xs[3]!, proof? := some xs[3]! }
    let dataOnly := (← getConstInfo ``Nat.add_comm).type
    let construction ← Term.elabTerm (← `(∀ (p : {n : Nat // True} → Prop) (h : True), p ⟨0, h⟩)) none
    let construction ← instantiateMVars construction
    let dictionary ← Term.elabTerm (← `(∀ (p : Nat → Prop) [ProofFlag], p instanceData)) none
    let dictionary ← instantiateMVars dictionary
    let env ← getEnv
    let lctx ← getLCtx
    unless ProofSelectorProjection.eligible env lctx source.statement &&
        !ProofSelectorProjection.eligible env lctx dataOnly &&
        !ProofSelectorProjection.eligible env lctx construction &&
        !ProofSelectorProjection.eligible env lctx dictionary do
      throwError "the structural gate did not distinguish a proof selector from a data equation, proof field, or instance"
    let goal : Source := { name := `goal, role := .negatedConjecture, statement := mkNot observed }
    let unobserved : Source := { goal with statement := mkNot (mkConst ``False) }
    let untouched ← ProofSelectorProjection.encode #[goal, source] #[source]
    unless untouched[1]!.statement == source.statement do
      throwError "selector used by the goal was erased"
    let unselected ← ProofSelectorProjection.encode #[unobserved, source] #[]
    unless unselected[1]!.statement == source.statement do
      throwError "an unselected selector premise was rewritten"
    let projected ← ProofSelectorProjection.encode #[unobserved, source] #[source]
    let some proof := projected[1]!.proof? | throwError "projected fact lost its proof"
    Meta.check proof
    let .forallE _ antecedent consequent _ := projected[1]!.statement |
      throwError "the projection removed its proof guard"
    unless antecedent == xs[0]! && consequent.isAppOfArity ``Exists 2 &&
        !consequent.containsFVar xs[1]!.fvarId! do
      throwError "expected a guarded existential without the selector"
