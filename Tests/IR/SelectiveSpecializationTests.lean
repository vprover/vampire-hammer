import VampireHammer.IR

open Lean Meta VampireHammer.IR

namespace SelectiveSpecializationTests

axiom f {α : Type} : α → α
axiom g {α : Type} : α → α
axiom unrelated {α : Type} : α → α
axiom f_rule {α : Type} (x : α) : f x = x
axiom g_rule {α : Type} (x : α) : g x = x
axiom other_rule {α : Type} (x : α) : unrelated x = x
def observed := f (g 0) ≠ 0

private def source (name : Name) : MetaM Source := do
  return { name, statement := (← getConstInfo name).type, proof? := some (mkConst name) }

-- Inject the failure at the translation boundary, independently of which
-- Lean constructs the current reifier handles. Only f_rule should be
-- instantiated, although both f and g occur at Nat and neither uses a class.
run_meta do
  let f ← source ``f_rule
  let g ← source ``g_rule
  let other ← source ``other_rule
  let goal : Source := {
    name := `goal, role := .negatedConjecture
    statement := (← getConstInfo ``observed).value! }
  let sources := #[g, f, other, goal]
  let first ← translate #[g, goal]
  unless first.rejected.isEmpty && first.problem.facts.size == 2 do throwError "bad fixture"
  let names := Std.HashSet.ofList [f.name, g.name, other.name]
  let recover := fun (t : Translation) => t.recoverRejected sources names {} []
  let failed := { first with rejected := #[(f.name, m!"failed"), (other.name, m!"unmatched")] }
  let result ← recover failed
  let #[kept, originalGoal, extra] := result.problem.facts | throwError "expected one new instance"
  unless kept.name == g.name && kept.tyParams.size == 1 && originalGoal.role == .negatedConjecture &&
      kept.body == first.problem.facts[0]!.body && originalGoal.body == first.problem.facts[1]!.body do
    throwError "recovery changed an accepted polymorphic premise or goal"
  let some proof := extra.proof? | throwError "no proof of the instance"
  check proof
  unless extra.tyParams.isEmpty && proof == mkApp (mkConst ``f_rule) (mkConst ``Nat) &&
      (← isDefEq (← inferType proof) extra.statement) do throwError "wrong instance: {proof}"
  let .ok _ := result.problem.check | throwError "ill-typed result"
  let .ok rendering := result.problem.toTPTPAuto | throwError "render failed"
  unless rendering.dialect == .tf1 do throwError "lost polymorphism"
  for t in [← recover first, ← recover result, ← withOptions (vampire.irInstances.set · false) (recover failed),
      ← failed.recoverRejected sources {} {} []], size in [2, 3, 2, 2] do
    unless t.problem.facts.size == size do throwError "unexpected specialization"

end SelectiveSpecializationTests
