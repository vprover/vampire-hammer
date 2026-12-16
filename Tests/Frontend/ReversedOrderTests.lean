import VampireHammer

namespace ReversedOrderTests
set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.executable "missing-order-test-prover"
set_option vampire.timeLimit 1
universe u

inductive Marked {α : Type u} (r : α → α → Prop) (x y : α) : Prop where
  | intro : r x y → Marked r x y

theorem mark {α : Type u} [LE α] {x y : α} (h : x ≤ y) :
    Marked (fun p q : α => p ≤ q) x y := .intro h

def Preserve (α : Type u) : Type u := α
instance {α : Type u} [i : LE α] : LE (Preserve α) := ⟨fun a b => i.le a b⟩

example {α : Type u} [LE α] (x y : α) (h : y ≤ x) :
    Marked (fun p q : α => q ≤ p) x y := by
  fail_if_success vampire only [h, mark]
  exact .intro h

def Rev (α : Type u) : Type u := α
instance revOrder {α : Type u} [i : LE α] : LE (Rev α) := ⟨fun a b => i.le b a⟩

example {α : Type u} [LE α] (x y : α) (h : y ≤ x) :
    Marked (fun p q : α => q ≤ p) x y := by
  fail_if_success vampire only [mark]
  fail_if_success vampire only [h]
  fail_if_success vampire only [h, mark] (directProof := false)
  fail_if_success vampire only [h, mark] (directProofHeartbeats := 0)
  vampire only [h, mark]

-- A stronger class supplies the comparison via an inherited projection.
class ReflexiveOrder (α : Type u) extends LE α where
  refl : ∀ a : α, a ≤ a

instance {α : Type u} [i : ReflexiveOrder α] : ReflexiveOrder (Rev α) where
  toLE := revOrder
  refl := i.refl

theorem markInherited {α : Type u} [ReflexiveOrder α] {x y : α} (h : x ≤ y) :
    Marked (fun p q : α => p ≤ q) x y := .intro h

example {α : Type u} [ReflexiveOrder α] (x y : α) (h : y ≤ x) :
    Marked (fun p q : α => q ≤ p) x y := by
  fail_if_success vampire only [markInherited]
  vampire only [h, markInherited]

attribute [-instance] revOrder

-- An erased dictionary must no longer suggest its carrier, even though
-- an instance of the stronger class on that carrier is still registered.
example {α : Type u} [ReflexiveOrder α] (x y : α) (h : y ≤ x) :
    Marked (fun p q : α => q ≤ p) x y := by
  fail_if_success vampire only [h, markInherited]
  exact .intro h

end ReversedOrderTests
