import VampireHammer

namespace SelectedOriginalGoalTests
set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.executable "/no-vampire-for-direct-proof-tests"
set_option vampire.unfoldingPlan false

opaque transform : (Nat → Nat) → Nat → Nat
opaque produce : Nat → Nat → Nat
def coded (x : Nat) : Nat → Nat := produce x
def next (x : Nat) : Nat → Nat := transform (produce x)

-- A selected rule can close the equality of functions before applying
-- funext. The two sides use separate definitional aliases.
example (a : Nat) (rule : ∀ i, transform (produce i) = produce (i+1)) :
    next a = coded (a+1) := by
  fail_if_success vampire only []
  fail_if_success vampire only [rule] (directProof := false)
  vampire only [rule]

-- The alias can also occur inside the function on the left.
example (a : Nat) (rule : ∀ i, transform (produce i) = produce (i+1)) :
    transform (coded a) = coded (a+1) := by
  fail_if_success vampire only []
  vampire only [rule]

opaque present : Nat → Prop
abbrev outside (x : Nat) : Prop := x ≠ 0
opaque weight : Prop → Nat

-- Unfolding only the selected equivalence would turn `outside` into
-- a negated equality. Keep the same head as in the original goal.
example (x : Nat) (repr : ∀ i, present i ↔ outside i)
    (value : ∀ i, weight (present i) = i) : weight (outside x) = x := by
  fail_if_success vampire only [repr]
  fail_if_success vampire only [value]
  vampire only [repr, value]

end SelectedOriginalGoalTests
