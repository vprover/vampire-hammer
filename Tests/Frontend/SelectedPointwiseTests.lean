import VampireHammer

namespace SelectedPointwiseTests

set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.executable "/no-vampire-for-pointwise-tests"
set_option vampire.unfoldingPlan false

-- Keep this carrier folded in the ordinary export. The selected rule
-- becomes applicable after two dependent function extensionality steps.
def Table (α : Type) := (i : Nat) → Fin (i + 1) → α

example {α : Type} (u v : Table α) (h : ∀ i j, u i j = v i j) : u = v := by
  fail_if_success vampire only []
  fail_if_success vampire only [h] (directProofHeartbeats := 0)
  vampire only [h]

def Test (α : Type) := α → Prop
def excluded {α : Type} (p : α → Prop) : Test α := fun a => ¬ p a

-- A selected equivalence can run in either direction beneath negation.
example {α : Type} (p q : α → Prop) (h : ∀ a, q a ↔ p a) :
    excluded p = excluded q := by
  fail_if_success vampire only []
  fail_if_success vampire only [h] (directProof := false)
  vampire only [h]

-- A single point is insufficient for a function equality.
example (p q : Test Nat) (_point : p 0 ↔ q 0) (allPoints : ∀ x, p x ↔ q x) :
    p = q := by
  fail_if_success vampire only [_point]
  vampire only [allPoints]

-- Preparation opens three binders before searching the selected rules.
-- The introduced premise is available even without a wildcard hint.
set_option vampire.decomposeGoals false in
example (p q r s : Nat → Nat → Prop)
    (pq : ∀ i j, p i j → q i j) (qr : ∀ i j, q i j → r i j)
    (rs : ∀ i j, r i j → s i j) : ∀ i j, p i j → s i j := by
  fail_if_success vampire only [pq, rs]
  vampire only [pq, qr, rs]

end SelectedPointwiseTests

namespace SelectedStructureTests

set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.cache false
set_option vampire.executable "/no-vampire-for-structure-tests"
set_option vampire.unfoldingPlan false

def allMarked (p q : Nat → Prop) := ∀ n : Subtype p, q n
def someMarked (p q : Nat → Prop) := ∃ n : Subtype p, q n

example (p q : Nat → Prop) : allMarked p q ↔ ∀ n, p n → q n := by
  vampire only []

example (p q : Nat → Prop) : (∃ n, ∃ _ : p n, q n) ↔ someMarked p q := by
  vampire only []

structure First (p : Prop) : Prop where
  evidence : p

structure Second (p : Prop) : Prop where
  witness : p

example (p : Prop) : First p ↔ Second p := by
  vampire only []

example (p q : Prop) (_h : First p ↔ Second q) : True := by
  fail_if_success have : First p ↔ Second q := by vampire only []
  trivial

end SelectedStructureTests
