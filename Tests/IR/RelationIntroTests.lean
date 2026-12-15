import VampireHammer
import VampireHammer.IR.Structures

open Lean Meta VampireHammer.IR

namespace RelationIntroTests

inductive Label : Nat → Prop where
  | exactZero : Label 0
  | existsAt (n : Nat) (witness : Nat) : Label n

private def laws (target : Expr) (limit := 8) : MetaM (Array Source) :=
  Structures.relationIntros #[{ name := `goal, role := .negatedConjecture, statement := mkNot target }] limit

run_meta do
  let zero := mkApp (mkConst ``Label) (mkNatLit 0)
  let other := mkApp (mkConst ``Label) (mkNatLit 1)
  unless (← laws zero).size == 1 do throwError "expected only the fully determined constructor"
  unless (← laws zero 0).isEmpty do throwError "ignored constructor bound"
  unless (← laws other).isEmpty do throwError "exported a constructor at another index or guessed a witness"
  unless (← laws (← mkEq (mkNatLit 1) (mkNatLit 1))).isEmpty do throwError "exported equality introduction"
  let statement ← getConstInfo ``Prod.Lex
  forallTelescope statement.type fun args _ => do
    let x := args[4]!
    let head := mkAppN (mkConst statement.name (statement.levelParams.map Level.param)) (args.extract 0 4)
    let target := mkApp2 head x x
    let entries ← laws target
    unless entries.size == 2 do throwError "expected both lexicographic constructors, got {entries.size}"
    for source in entries do
      let some proof := source.proof? | throwError "missing constructor proof"
      if proof.hasMVar || source.statement.hasMVar then throwError "metavariable escaped matching"
      check proof
      unless ← isDefEq (← inferType proof) source.statement do throwError "wrong constructor proof"
      forallTelescope source.statement fun xs result => do
        unless xs.size == 1 && (← isProp (← inferType xs[0]!)) && (← isDefEq result target) do
          throwError "unexpected introduction law {source.statement}"

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.portfolioCores 1

example {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (x : α × β)
    (hr : ∀ a, r a a) : Prod.Lex r s x x := by
  vampire only [*]

example {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (x : α × β)
    (hs : ∀ b, s b b) : Prod.Lex r s x x := by
  vampire only [*]

section
set_option vampire.onlyFacts true
local instance {α β : Type} [LE α] [LE β] : LE (α ⊕ β) :=
  ⟨Sum.LiftRel (· ≤ ·) (· ≤ ·)⟩

-- The solver sees LE.le in the conjecture. The constructor proof uses
-- Sum.LiftRel, and its premise must still require the base comparison.
example {α β : Type} [LE α] [LE β] {x y : α} (h : x ≤ y) :
    (Sum.inl x : α ⊕ β) ≤ Sum.inl y := by
  run_tac
    let target ← Elab.Tactic.getMainTarget
    let entries ← laws target
    unless entries.size == 1 do throwError "expected one constructor for {target}"
    let source := entries[0]!
    let some proof := source.proof? | throwError "missing constructor proof"
    check proof
    unless ← isDefEq (← inferType proof) source.statement do throwError "bad projected proof"
    unless source.statement.getForallBody == target do throwError "lost the surface relation"
    let expected ← Elab.Tactic.getFVarId (mkIdent `h)
    unless ← isDefEq source.statement (← mkArrow (← expected.getType) target) do
      throwError "expected the base comparison as the only premise"
  vampire only [h]

example {α β : Type} [LE α] [LE β] {x y : β} (h : x ≤ y) :
    (Sum.inr x : α ⊕ β) ≤ Sum.inr y := by
  vampire only [h]
end

end RelationIntroTests
