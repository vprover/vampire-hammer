import VampireHammer
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Basic.Rel
import Mathlib.Order.Interval.Set.Basic

/-! Membership unfoldings (`Instances.membershipUnfoldings`) and the parametric
atoms they meet. Each proof below needs one of them and is replayed. -/

-- Set-like substructures in an equation that mentions no membership:
-- `x ∈ mker f ↔ f x = 0`, `x ∈ prod s t ↔ x.1 ∈ s ∧ x.2 ∈ t`, `x ∈ ⊥ ↔ x = 0`,
-- `x ∈ ⊤ ↔ True`, the closed `x ∈ mker (fst M N) ↔ x.1 = 0`, and the
-- extensionality of `AddSubmonoid (M × N)` from the equation itself.
example {M N : Type*} [AddZeroClass M] [AddZeroClass N] :
    AddMonoidHom.mker (AddMonoidHom.fst M N) = AddSubmonoid.prod ⊥ ⊤ := by
  vampire [SetLike.ext]

-- A set behind an abbreviation (`SetRel α β := Set (α × β)`); the hypothesis
-- `(a, b) ∈ R` is an instance of the atom family `fun b => (a, b) ∈ R` of the
-- unfolding's `∃ b, (a, b) ∈ R ∧ (b, c) ∈ S`.
example {α β γ : Type*} {R : SetRel α β} {S : SetRel β γ} {a : α} {b : β} {c : γ}
    (hab : (a, b) ∈ R) (hbc : (b, c) ∈ S) : (a, c) ∈ R.comp S := by
  vampire

-- A definition equation (`Instances.definitionEquations`): the alignment
-- writes `toDual x` as `Equiv.refl α x = id x`, and only `∀ x, id x = x`
-- says what `id` is.
example {α : Type*} [Preorder α] (a b : α) :
    Set.Icc (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.ofDual ⁻¹' Set.Icc b a := by
  vampire [Set.ext, and_comm]
