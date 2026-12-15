import VampireHammer

open Lean Elab Tactic

namespace ConstructorWitnessTests

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.decomposeGoals false
set_option vampire.timeLimit 4

inductive Shape (n : Nat) where
  | point : Fin n → Shape n
  | empty : Shape n

def Good {n : Nat} : Shape n → Prop
  | .point _ => True
  | .empty => False

theorem goodPoint (a : Fin n) : Good (.point a) := trivial

private def expectWitness (tactic : Syntax) (expected : Bool) (fallback : Bool := false) : TacticM Unit := do
  let saved ← getTraceState
  try
    withOptions (·.setBool `trace.vampire.routes true) (evalTactic tactic)
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    let witnessed := messages.any (·.contains "constructor-witness substitution closed the goal")
    let restored := messages.any (·.contains "constructor-witness attempt failed; retrying the original goal")
    unless witnessed == expected && restored == fallback && messages.any (·.contains "replayed successfully") do
      throwError "expected Vampire replay with constructor-witness route = {expected}"
  finally
    setTraceState saved

example (actual : Shape n) (observed : ∃ a : Fin n, Shape.point a = actual) : Good actual := by
  fail_if_success have : Good actual := by vampire only [goodPoint]
  run_tac do
    let hint := mkIdent `observed
    expectWitness (← `(tactic| vampire only [$hint:ident, goodPoint])) true

opaque Fiber {n : Nat} : Shape n → Type
opaque property {n : Nat} {s : Shape n} : Fiber s → Prop

-- Goal-only rewriting cannot move a local into a different fiber. The
-- original goal and its selected dependent hypothesis remain available.
example (actual : Shape n) (value : Fiber actual)
    (_observed : ∃ a : Fin n, actual = Shape.point a) (checked : property value) :
    property value := by
  run_tac do
    let hint := mkIdent `_observed
    let premise := mkIdent `checked
    expectWitness (← `(tactic| vampire only [$hint:ident, $premise:ident])) false

opaque unknown {n : Nat} : Shape n → Prop

-- Transport is possible, but the selected fact is about `actual`, and the
-- rewritten search cannot establish `unknown` at the new witness.
example (actual : Shape n) (_observed : ∃ a : Fin n, actual = Shape.point a)
    (checked : unknown actual) : unknown actual := by
  run_tac do
    let hint := mkIdent `_observed
    let premise := mkIdent `checked
    expectWitness (← `(tactic| vampire only [$hint:ident, $premise:ident])) false true

end ConstructorWitnessTests
