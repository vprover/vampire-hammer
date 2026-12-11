import FixedPremiseEval

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.decomposeGoals false
set_option vampire.irInstances false

theorem fixedCarrierPremises (p q : (n : Nat) → Fin n → Prop)
    (witness : ∀ n : Nat, ∃ x : Fin (n + 1), p (n + 1) x)
    (step : ∀ (n : Nat) (x : Fin n), p n x → q n x)
    (n : Nat) : ∃ x : Fin (n + 1), q (n + 1) x := by
  fixed_premises [witness, step] using
    (let ⟨x, h⟩ := witness n; ⟨x, step (n + 1) x h⟩)
