import VampireHammer
import Mathlib.Data.Set.Function
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.AddConstMap.Equiv
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-!
Small, live Lean-to-Vampire-to-Lean integration tests using mathlib definitions
and explicitly selected premises. No theorem under test is supplied as a hint,
and every proof ends with `vampire`, without a fallback tactic.

Run sequentially with Tests/scripts/run-mathlib-hammer.py. Each theorem retains its
own TF0 input, TSTP output, stderr, and exit status in artifacts/mathlib-hammer.
The runner caps Vampire memory in both the scheduler and portfolio workers.
-/

set_option vampire.timeLimit 5
set_option vampire.use_portfolio true
set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
-- Inhabitation instances are consumed by the exporter, not the final proof.
set_option linter.unusedSectionVars false

namespace MathlibHammerTests

section Sets
variable {α : Type} [Nonempty α]

set_option vampire.outputPath "artifacts/mathlib-hammer/subset_trans.p" in
theorem subset_trans (s t u : Set α) (hst : s ⊆ t) (htu : t ⊆ u) : s ⊆ u := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/inter_subset.p" in
theorem inter_subset (s t u : Set α) (h : s ⊆ u) : s ∩ t ⊆ u := by
  vampire [h]

set_option vampire.outputPath "artifacts/mathlib-hammer/subset_union.p" in
theorem subset_union (s t u : Set α) (h : s ⊆ t) : s ⊆ t ∪ u := by
  vampire [h]

set_option vampire.outputPath "artifacts/mathlib-hammer/union_subset.p" in
theorem union_subset (s t u : Set α) (hs : s ⊆ u) (ht : t ⊆ u) : s ∪ t ⊆ u := by
  vampire [hs, ht]

set_option vampire.outputPath "artifacts/mathlib-hammer/subset_inter.p" in
theorem subset_inter (s t u : Set α) (ht : s ⊆ t) (hu : s ⊆ u) : s ⊆ t ∩ u := by
  vampire [ht, hu]

set_option vampire.outputPath "artifacts/mathlib-hammer/diff_subset.p" in
theorem diff_subset (s t u : Set α) (h : s ⊆ u) : s \ t ⊆ u := by
  vampire [h]

set_option vampire.outputPath "artifacts/mathlib-hammer/compl_antitone.p" in
theorem compl_antitone (s t : Set α) (h : s ⊆ t) : tᶜ ⊆ sᶜ := by
  vampire [h]

set_option vampire.outputPath "artifacts/mathlib-hammer/disjoint_subset.p" in
theorem disjoint_subset (s t u : Set α) (h : s ⊆ t) (hd : Disjoint t u) :
    Disjoint s u := by
  simp only [Set.disjoint_left] at hd ⊢
  vampire [h, hd]

end Sets

section Functions
variable {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]

set_option vampire.outputPath "artifacts/mathlib-hammer/injective_comp.p" in
theorem injective_comp (f : α → β) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  vampire [*]

set_option vampire.outputPath "artifacts/mathlib-hammer/surjective_comp.p" in
theorem surjective_comp (f : α → β) (g : β → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  vampire [*]

set_option vampire.outputPath "artifacts/mathlib-hammer/injective_of_left_inverse.p" in
theorem injective_of_left_inverse (f : α → β) (g : β → α)
    (h : Function.LeftInverse g f) : Function.Injective f := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/surjective_of_right_inverse.p" in
theorem surjective_of_right_inverse (f : α → β) (g : β → α)
    (h : Function.RightInverse g f) : Function.Surjective f := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/injective_comp_cancel.p" in
theorem injective_comp_cancel (f : α → β) (g : β → γ)
    (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/preimage_mono.p" in
theorem preimage_mono (f : α → β) (s t : Set β) (h : s ⊆ t) :
    f ⁻¹' s ⊆ f ⁻¹' t := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/image_mono.p" in
theorem image_mono (f : α → β) (s t : Set α) (h : s ⊆ t) :
    f '' s ⊆ f '' t := by
  vampire [h]

set_option vampire.outputPath "artifacts/mathlib-hammer/image_preimage_subset.p" in
theorem image_preimage_subset (f : α → β) (s : Set β) : f '' (f ⁻¹' s) ⊆ s := by
  vampire []

end Functions

section Orders
variable {α : Type} [PartialOrder α] [Nonempty α]

set_option vampire.outputPath "artifacts/mathlib-hammer/le_of_le_of_eq.p" in
theorem le_of_le_of_eq (a b c : α) (hab : a ≤ b) (hbc : b = c) : a ≤ c := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/le_chain.p" in
theorem le_chain (a b c d : α) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/eq_of_le_chain.p" in
theorem eq_of_le_chain (a b c : α) (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a) : a = c := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/monotone_chain.p" in
theorem monotone_chain (f : α → α) (hf : Monotone f) (a b c : α)
    (hab : a ≤ b) (hbc : b ≤ c) : f a ≤ f c := by
  vampire

end Orders

section Algebra
variable {G : Type} [Group G]

set_option vampire.outputPath "artifacts/mathlib-hammer/inverse_cancel.p" in
theorem inverse_cancel (a b : G) : a⁻¹ * (a * b) = b := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/mul_left_cancel.p" in
theorem mul_left_cancel (a b c : G) (h : a * b = a * c) : b = c := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/mul_right_cancel.p" in
theorem mul_right_cancel (a b c : G) (h : b * a = c * a) : b = c := by
  vampire

set_option vampire.outputPath "artifacts/mathlib-hammer/solve_mul_eq.p" in
theorem solve_mul_eq (a b c : G) (h : a * b = c) : b = a⁻¹ * c := by
  vampire

end Algebra

section Bridges

-- Require the concrete bridges to make it through search and checked replay.
set_option vampire.directProof false
set_option vampire.cache false

set_option vampire.focusedSearch false in
set_option vampire.parallel false in
set_option vampire.portfolioCores 1 in
theorem mul_smul_comm_from_smul_comm {A B : Type} [Mul B] [SMul A B]
    [SMulCommClass A B B] (s : A) (x y : B) : x * s • y = s • (x * y) := by
  vampire [smul_comm]

example (n : ℕ) (x y : ℤ) (h : (x : ZMod n) = (y : ZMod n)) : (n : ℤ) ∣ y - x := by
  vampire

example (n : ℕ) (x y : ℤ) (h : (x : ZMod n) = (y : ZMod n)) : (n : ℤ) ∣ y - x := by
  vampire only [h, ZMod.intCast_eq_intCast_iff_dvd_sub]
example {q : ℤ} {o s : ℕ}
    (h : (q : ZMod (2 ^ (s + 1))) ^ o = 1) : (2 : ℤ) ^ (s + 1) ∣ q ^ (o * 2) - 1 := by
  have hDvd := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (q ^ (o * 2)) (2 ^ (s + 1))).1
    (by simp [h, pow_mul])
  have hBridge : (2 : ℤ) ^ (s + 1) ∣ q ^ (o * 2) - 1 := by exact_mod_cast hDvd
  vampire only [h, hBridge]

example {G Δ : Type*} [Group G] [Group Δ] {e : Δ →* G} {K : Subgroup G}
    {r : DoubleCoset.Quotient (e.range : Set G) (K : Set G) → G}
    (hr : ∀ c, DoubleCoset.mk e.range K (r c) = c) {c d}
    (hFree : ∀ γ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1)
    (γ : Δ) (hMem : (r c)⁻¹ * e γ * r d ∈ K) : c = d ∧ γ = 1 := by
  have hSame : DoubleCoset.mk e.range K (r d) = DoubleCoset.mk e.range K (r c) :=
    DoubleCoset.eq.2 ⟨e γ, ⟨γ, rfl⟩, _, inv_mem hMem, by group⟩
  vampire only [hr, hSame, hFree, hMem]

-- `AddChar A M` mentions the instances on `A` and `M`, so it is a ground sort:
-- a family over `A` and `M` alone would leave them out of scope.
set_option vampire.focusedSearch false in
example {A M : Type} [AddMonoid A] [Monoid M] : ⇑(1 : AddChar A M) = 1 := by
  vampire

set_option vampire.focusedSearch false in
example {A M : Type} [AddMonoid A] [Monoid M] : ⇑(0 : AddChar A M) = 1 := by
  vampire

section
attribute [-simp] AddConstEquiv.symm_refl

-- Unfolded, both sides are `AddConstEquiv.mk e h`. The field's binder type
-- `∀ x, e (x + a) = e x + a` and the proof's own `Function.Semiconj …` are one
-- sort, and the two proofs one symbol.
set_option vampire.focusedSearch false in
example {G : Type} [Add G] (a : G) :
    (AddConstEquiv.refl a).symm = AddConstEquiv.refl a := by
  vampire (unfold := [AddConstEquiv.symm, AddConstEquiv.refl, Equiv.symm, Equiv.refl])

end

end Bridges

section Multisets

attribute [-simp] Multiset.product_singleton

set_option vampire.directProof false in
set_option vampire.cache false in
set_option vampire.focusedSearch false in
set_option vampire.parallel false in
set_option vampire.portfolioCores 1 in
example {α β : Type*} (a : α) (b : β) :
    ({a} : Multiset α) ×ˢ ({b} : Multiset β) = {(a, b)} := by
  vampire [Multiset.bind_singleton, Multiset.map_singleton]

end Multisets

set_option vampire.directProof false in
set_option vampire.cache false in
example {α : Type*} [Fintype α] [Nonempty α] : (Finset.univ : Finset α) ≠ ∅ := by
  vampire [*, Finset.univ_eq_empty_iff]

section ConstructorReduction

attribute [-simp] WithTop.map_one WithTop.add_top DFinsupp.extendWith_none DFinsupp.extendWith_some

set_option vampire.directProof false
set_option vampire.cache false

example {α β : Type*} [One α] (f : α → β) :
    (1 : WithTop α).map f = (f 1 : WithTop β) := by
  vampire

example {α : Type*} [Add α] (x : WithTop α) : x + ⊤ = ⊤ := by
  vampire

example {ι : Type*} {α : Option ι → Type*} [∀ i, Zero (α i)]
    (f : Π₀ i, α (some i)) (a : α none) : f.extendWith a none = a := by
  vampire

end ConstructorReduction

-- Audit representatives of universal, existential, ordered, and algebraic proofs.
#print axioms subset_trans
#print axioms surjective_comp
#print axioms eq_of_le_chain
#print axioms mul_left_cancel

end MathlibHammerTests
