import VampireHammer
import Mathlib.Data.Int.Order.Basic

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"

-- Its law has a dependent data binder that Auto cannot monomorphize.
private opaque acceptsDependent : ((n : Nat) → Fin (n + 1)) → Prop := fun _ => True

class OptionalDependentLaw : Type where
  law : acceptsDependent (fun n => ⟨0, Nat.zero_lt_succ n⟩)

-- Unrelated automatic laws must not prevent an ordinary first-order proof.
set_option vampire.outputPath "artifacts/optional-dependent-law.p" in
theorem optional_dependent_law_replay [OptionalDependentLaw] (P : Prop)
    (positive : P) (negative : ¬P) : False := by
  vampire [positive, negative]

#print axioms optional_dependent_law_replay

-- An unsupported explicit hint instance can be omitted on the existing
-- monomorphization retry. Independent supported hints must still prove the goal.
theorem unsupported_explicit_hint_replay [OptionalDependentLaw] (P : Prop)
    (positive : P) (negative : ¬P) : False := by
  vampire [positive, negative, OptionalDependentLaw.law]

#print axioms unsupported_explicit_hint_replay



class UsableAutomaticLaw (P Q : Nat → Prop) : Prop where
  transfer : ∀ n, P n → Q n

-- An unsupported automatic fact must not discard an independent usable law.
set_option vampire.outputPath "artifacts/optional-law-preservation.p" in
theorem usable_automatic_law_survives (P Q : Nat → Prop)
    [OptionalDependentLaw] [UsableAutomaticLaw P Q] (n : Nat) (p : P n) : Q n := by
  vampire [p]

-- Reverse the instance order to check failed abstraction leaves no stale binders.
set_option vampire.outputPath "artifacts/optional-law-preservation-reversed.p" in
theorem usable_automatic_law_survives_reversed (P Q : Nat → Prop)
    [UsableAutomaticLaw P Q] [OptionalDependentLaw] (n : Nat) (p : P n) : Q n := by
  vampire [p]

#print axioms usable_automatic_law_survives
#print axioms usable_automatic_law_survives_reversed
