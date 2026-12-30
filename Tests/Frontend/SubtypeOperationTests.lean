import Mathlib.Data.Vector.Basic
import VampireHammer

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.decomposeGoals false
set_option vampire.timeLimit 3

-- The selected lemma knows about a list read, while the conclusion reads a
-- vector. The checked operation bridge exposes the list and the cast index.
example : type_of% @List.Vector.get_replicate := by
  intros
  vampire only [List.getElem_replicate]

open Lean Meta Elab VampireHammer.IR

-- Absent a selected premise about the projected operation, nothing is
-- added.
run_meta Term.TermElabM.run' do
  let ty := (← getConstInfo ``List.Vector.get_replicate).type
  forallTelescope ty fun _ target => do
    let goal : Source := { name := `goal, role := .negatedConjecture, statement := mkNot target }
    let unrelated : Source := { name := `selected, statement := mkConst ``True }
    let selected := ({} : Std.HashSet Name).insert `selected
    let extras ← SubtypeProjection.operationBridges #[goal, unrelated] selected
    unless extras.isEmpty do throwError "an unrelated premise received an operation bridge"

-- Observing x.val gives evidence for the defining predicate of x, including
-- when the predicate is a definition hiding a negated equality.
private def excludes (a x : Nat) := x ≠ a

example (a : Nat) (x : {n : Nat // excludes a n}) : x.val ≠ a := by
  run_tac do
    let target ← Lean.Elab.Tactic.getMainTarget
    let source : Source := {name := `goal, role := .negatedConjecture, statement := mkNot target}
    let facts ← SubtypeProjection.observedProperties #[source, source]
    unless facts.size == 2 do throwError "expected a folded and reduced predicate: {facts.map (·.statement)}"
    for fact in facts do
      let some proof := fact.proof? | throwError "missing property proof"
      check proof
      unless ← isDefEq (← inferType proof) target do throwError "wrong subtype property"
  exact x.property

-- Both projections occur under a binder. Only the outer value can supply
-- a standalone property proof in the context consuming these facts.
run_meta Term.TermElabM.run' do
  let type ← Term.elabType (← `(∀ x : {n : Nat // n > 0}, ∀ y : {n : Nat // n > 1},
    x.val > 0 ∧ y.val > 1))
  Term.synthesizeSyntheticMVarsNoPostponing
  forallBoundedTelescope (← instantiateMVars type) (some 1) fun _ target => do
    let goal : Source := { name := `goal, statement := target }
    let facts ← SubtypeProjection.observedProperties #[goal]
    if facts.isEmpty then throwError "missing property for outer value"
    for fact in facts do
      let some proof := fact.proof? | throwError "missing property proof"
      check proof
      unless ← isDefEq (← inferType proof) fact.statement do throwError "invalid property"
