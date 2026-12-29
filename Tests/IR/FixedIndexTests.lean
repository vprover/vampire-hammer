import VampireHammer.IR

open Lean Meta Elab Tactic VampireHammer.IR

namespace FixedIndex

set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false

structure Index (α : Type) where
  act : α → α

def ident (α : Type) : Index α := ⟨id⟩

structure Map {α : Type} (i : Index α) where
  apply : α → α

opaque observe {F : Type} (_ : F) (_ : Nat) : Nat
opaque combine {F : Type} (x _ : F) : F := x
opaque related {F : Type} (_ _ : F) : Prop

-- The term index is fixed by the type parameter. Keep equality congruence
-- available both for map variables and for composite map expressions.
example {α : Type} (f g : Map (ident α)) (x : Nat) :
    observe (combine f g) x = observe (combine f g) x := by
  run_tac
    let some (_, lhs, _) := (← getMainTarget).eq? | failure
    let a := lhs.getAppArgs
    let op := a[1]!
    let f := op.getAppArgs[1]!
    let g := op.getAppArgs[2]!
    let call (z : Expr) := mkApp3 lhs.getAppFn a[0]! z a[2]!
    let rel (u v : Expr) := mkApp3 (mkConst ``related) a[0]! u v
    let check : ReifyM Unit := do
      let .app (.app head map) arg ← Reify.reifyTerm lhs
        | throwError "the map argument disappeared"
      let .app (.app headF tf) argF ← Reify.reifyTerm (call f)
        | throwError "the first variable was hidden"
      let .app (.app headG tg) argG ← Reify.reifyTerm (call g)
        | throwError "the second variable was hidden"
      unless head == headF && headF == headG && arg == argF && argF == argG do
        throwError "different symbols for one operation"
      unless tf != tg && map == (← Reify.reifyTerm op) do
        throwError "the composite map was disconnected from its own term"
      let .app (.app p left) right ← Reify.reifyTerm (rel f g)
        | throwError "relation arguments disappeared"
      let .app (.app q u) v ← Reify.reifyTerm (rel g g)
        | throwError "a repeated relation argument disappeared"
      unless p == q && left == tf && right == tg && u == tg && v == tg do
        throwError "different symbols for one relation"
    discard <| (check.run {}).run {}
  rfl

-- A genuine value index must remain available inside a quantified formula.
-- The two sides of the equality share a variable, even though its two
-- occurrences are underneath values of a variable-indexed type.
def pick (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

theorem indexed (n : Nat) : observe (pick n) n = observe (pick n) n := rfl

run_meta do
  let t ← translate #[{ name := ``indexed, statement := (← getConstInfo ``indexed).type }]
  unless t.problem.facts.size == 1 do throwError "quantified value index rejected"
  let .ok _ := t.problem.toTPTPAuto | throwError "failed to render variable index"

-- A type family parameter can be part of an opaque sort without hiding
-- the polymorphic predicate that takes the sort as its argument.
structure Bundle {α : Type} (β : α → Type) where
  x : α
  y : β x

opaque marked (_ : Type) : Prop

private def checkMarker (goal : Expr) (expected : Bool) : MetaM Unit := do
  let .forallE _ source _ _ := goal | failure
  let check : ReifyM Unit := do
    let term ← Reify.reifyTerm source
    let actual ← match term with
      | .const _ [ty] => pure (ty == (← Reify.reifyType source.appArg!))
      | _ => pure false
    unless actual == expected do
      throwError "unexpected representation of {source}, got {repr term}"
  discard <| (check.run {}).run {}

example {α : Type} (β : α → Type) : marked (Bundle β) → marked (Bundle β) := by
  run_tac checkMarker (← getMainTarget) true
  exact id

-- Neither predicates nor ordinary values are fixed type families.
example {α : Type} (p : α → Prop) : marked (Subtype p) → marked (Subtype p) := by
  run_tac checkMarker (← getMainTarget) false
  exact id

example (n : Nat) : marked (Fin n) → marked (Fin n) := by
  run_tac checkMarker (← getMainTarget) false
  exact id

example (β : Nat → Type) (n : Nat) : marked (β n) → marked (β n) := by
  run_tac checkMarker (← getMainTarget) false
  exact id

end FixedIndex
