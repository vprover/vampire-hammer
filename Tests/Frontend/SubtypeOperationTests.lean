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
