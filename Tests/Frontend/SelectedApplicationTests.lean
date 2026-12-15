import VampireHammer
import VampireHammer.Export.BridgeLemmas

open Lean Meta VampireHammer

namespace SelectedApplicationTests

set_option vampire.onlyFacts true
set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.portfolioCores 1

private def hintFor (n : Name) : MetaM Premise.Premise := do
  let c ← getConstInfo n
  return {
    proof := mkConst n (c.levelParams.map Level.param), statement := c.type,
    levelParams := c.levelParams.toArray, origin := .hint n.toString }

private def checkHint (goal : Expr) (hints : Array Premise.Premise) (expected : Bool) : MetaM Unit := do
  let facts ← Export.BridgeLemmas.collect hints goal none false
  let matching ← facts.findM? fun fact => isDefEq fact.statement goal
  unless matching.isSome == expected do
    throwError "expected goal specialization = {expected}, got {facts.map (·.statement)}"
  if let some fact := matching then
    check fact.proof
    if fact.proof.hasMVar || fact.proof.hasSorry || !(← isDefEq (← inferType fact.proof) goal) then
      throwError "invalid instance proof"

class Root (α : Type) where
  root : α

inductive Known {α : Type} (x : α) : Prop where
  | intro

inductive Ready {α : Type} (x : α) : Prop where
  | intro

theorem readyAt {α : Type} [Root α] (x : α) (_ : Known (Root.root (α := α))) :
    Ready x := .intro

theorem pointwise {β : Nat → Type} [∀ i, Root (β i)] (i : Nat) (x : β i)
    (h : ∀ j, Known (Root.root (α := β j))) : Ready x := readyAt x (h i)

-- The conclusion fixes the carrier. The dictionary appears only in the
-- premise and can be determined by applying the local proof at i.
run_meta do
  forallTelescope (← getConstInfo ``pointwise).type fun xs goal => do
    let h := xs.back!
    let localFact : Premise.Premise :=
      { proof := h, statement := ← inferType h, origin := .hypothesis `h }
    let rule ← hintFor ``readyAt
    checkHint goal #[rule] false
    checkHint goal #[rule, localFact] true

def Reversed (α : Type) := α

class PointedRelation (α : Type) where
  holds : α → α → Prop
  point : α
  step : α → α

open PointedRelation

class Laws (α : Type) [PointedRelation α] : Prop where
  backward : ∀ a : α, holds (step a) point
  forward : ∀ a : α, holds point (step a)

instance reversedRelation {α : Type} [PointedRelation α] : PointedRelation (Reversed α) where
  holds a b := holds (α := α) b a
  point := point (α := α)
  step := step (α := α)

instance reversedLaws {α : Type} [PointedRelation α] [Laws α] : Laws (Reversed α) where
  backward := Laws.forward (α := α)
  forward := Laws.backward (α := α)

theorem forwardGoal {α : Type} [PointedRelation α] [Laws α] (x : α) :
    holds point (step x) := Laws.forward x

-- Only a selected instance suggests the reversed relation. Merely having
-- that instance in the environment must not trigger the extra attempt.
run_meta do
  forallTelescope (← getConstInfo ``forwardGoal).type fun _ goal => do
    let backward ← hintFor ``Laws.backward
    checkHint goal #[backward] false
    checkHint goal #[backward, ← hintFor ``reversedLaws] true

-- These checks must close directly, including when a map rule is polymorphic.
set_option vampire.executable "missing-selected-premise-test-prover"

universe u v
structure Magma (α : Type u) where
  op : α → α → α

structure Hom {α : Type u} {β : Type v} (A : Magma α) (B : Magma β) where
  act : α → β
  map_op : ∀ x y, B.op (act x) (act y) = act (A.op x y)

def twice {α : Type u} (A : Magma α) (x y : α) : α :=
  A.op (A.op x y) (A.op y x)

example {α : Type u} {β : Type v} (A : Magma α) (B : Magma β) (f : Hom A B)
    (x y : α) : twice B (f.act x) (f.act y) = f.act (twice A x y) := by
  fail_if_success vampire only []
  vampire only [Hom.map_op]

example {α : Type u} {β : Type v} (A : Magma α) (B : Magma β) (f : α → β)
    (h : ∀ x y, B.op (f x) (f y) = f (A.op x y)) (x y : α) :
    twice B (f x) (f y) = f (twice A x y) := by
  fail_if_success vampire only []
  vampire only [h]

example (f g : Nat → Nat) (h : ∀ i, f i = g i) (x : Nat) :
    f (f x) = g (g x) := by
  fail_if_success vampire only []
  vampire only [h]

def Implies (P Q : Nat → Prop) := ∀ i, P i → Q i

example (P R S : Nat → Nat → Prop) (a b : Nat)
    (top : ∀ x y, Implies (P y) (P x) → S x y)
    (step : ∀ {x y i}, R x y → P y i → P x i) (h : R a b) : S a b := by
  fail_if_success vampire only [top, step]
  fail_if_success vampire only [top, h]
  vampire only [top, step, h]

-- The conclusion leaves y undetermined. Matching the supplied proof of
-- P b fixes y before the remaining premise is checked.
example (P Q : Nat → Prop) (R : Nat → Nat → Prop) (a b : Nat)
    (rule : ∀ {x y}, R x y → P y → Q x) (h : R a b) (p : P b) : Q a := by
  fail_if_success vampire only [rule, h]
  vampire only [rule, h, p]

end SelectedApplicationTests
