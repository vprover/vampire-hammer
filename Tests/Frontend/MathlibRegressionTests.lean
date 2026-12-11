import VampireHammer
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.CompleteLattice.Basic

/-!
Regressions for export failures found in a mathlib development. Each call
failed before its fix: the focused problem lost a logical link (an atom without
its argument, a lemma without its instance at a hypothesis's type, a carrier's
laws, an induction hypothesis), or a misnamed fact was reported without help.
-/

set_option vampire.cache false
set_option maxHeartbeats 4000000

namespace MathlibRegressionTests

/-! An application whose type depends on a term (`A.ValueGroup` on `A`) is
one atom over that term *and* over its other data: `c(A, x)`, not `c(A)`. -/

example {K : Type} [Field K] (A : ValuationSubring K) (x y : K) (h : x = y)
    (hy : A.valuation y < 1) : A.valuation x < 1 := by
  vampire only [h, hy]

/-! A premise with dependent instance binders is instantiated at every type
the problem meets it at, not only at the goal's. -/

def myStab (G : Type) {α : Type} [Group G] [MulAction G α] (a : α) : Subgroup G :=
  MulAction.stabilizer G a

theorem mem_myStab_iff {G α : Type} [Group G] [MulAction G α] {a : α} {g : G} :
    g ∈ myStab G a ↔ ∀ x : α, (g • x = a ↔ x = a) := by
  simp only [myStab, MulAction.mem_stabilizer_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ smul_left_cancel g (hx.trans h.symm), ?_⟩, fun h ↦ (h a).2 rfl⟩
  rintro rfl
  exact h

example {G H α β : Type} [Group G] [Group H] [MulAction G α] [MulAction H β] (a : α) (b : β)
    (g : G) (h : H) (hh : h ∈ myStab H b)
    (H1 : (∀ y : β, (h • y = b ↔ y = b)) → ∀ x : α, (g • x = a ↔ x = a)) :
    g ∈ myStab G a := by
  vampire only [mem_myStab_iff, hh, H1]

/-! Matrix multiplication stays an operation of the matrix ring: no pointwise
goal, no unfolding to entry sums, and its associativity and absorption laws
are discovered from its instances. -/

example {n k : Type} [Fintype n] [DecidableEq n] [Field k] (ε g Z : Matrix n n k)
    (hg : ε * (g * ε) = g * ε) (hεZ : ε * Z = Z) (hZε : Z * ε = 0) :
    ε * (g * Z) = g * Z ∧ g * Z * ε = 0 := by
  vampire

/-! Induction on a local variable generalizes the hypotheses that mention it,
also with `only`. -/

example (c f g : ℕ → ℤ) (m : ℕ) (hg : ∀ j, j < m → g j = c j * f j) :
    ∏ j ∈ Finset.range m, g j = (∏ j ∈ Finset.range m, c j) * ∏ j ∈ Finset.range m, f j := by
  vampire only [hg, Finset.prod_range_zero, Finset.prod_range_succ, mul_one,
    mul_mul_mul_comm, Nat.lt_succ_of_lt, Nat.lt_succ_self]

/-! A fact that does not elaborate names the same lemma in the namespaces of
the goal: under `open Filter`, `mem_top` is `Filter.mem_top`. -/

/--
error: Function expected at
  mem_top
but this term has type
  ?m.10 ∈ ⊤ ↔ ?m.10 = Set.univ

Note: Expected a function because this term is being applied to the argument
  g

vampire: the fact `mem_top g` did not elaborate; did you mean `Subgroup.mem_top`?
-/
#guard_msgs in
open Filter in
example {G : Type} [Group G] (S : Subgroup G) (h : S = ⊤) (g : G) : g ∈ S := by
  vampire only [h, mem_top g]

/-! Instance-erased sorts (`vampire.irEraseInstanceSorts`): `Subgroup G` and
`Submodule R M` are sorts without their instances, so the lemmas stay
polymorphic over them, and the TF1 proof replays with the instances recovered
from the constants' annotations and the ground occurrences. -/

example {G : Type} [Group G] (H K : Subgroup G) (g : G) (hg : g ∈ H) (hHK : H ≤ K) :
    g⁻¹ ∈ K := by
  vampire only (irInstanceMode := "equations") (irEraseInstanceSorts := true)
    (focusedSearch := false) (directProof := false) [hg, hHK, Subgroup.inv_mem, SetLike.le_def]

example {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (p q : Submodule R M) (x : M)
    (hx : x ∈ p) : x ∈ q ⊔ p := by
  vampire only (irInstanceMode := "equations") (irEraseInstanceSorts := true)
    (focusedSearch := false) (directProof := false) [hx, Submodule.mem_sup_right]

/-! A Skolem witness over an index type without inhabitation evidence:
`A ∨ ∃ i : ι, B i` prenexes only for a nonempty `ι`. The refutation Vampire
found replays under `Nonempty ι`, and the empty case closes in Lean, without
another search (`Monotone.map_iInf_le`). -/

example {α β ι : Type*} [CompleteLattice α] [CompleteLattice β] {s : ι → α} {f : α → β}
    (hf : Monotone f) : f (iInf s) ≤ ⨅ i, f (s i) := by
  vampire (focusedSearch := false) [hf, le_iInf, iInf_le]

end MathlibRegressionTests
