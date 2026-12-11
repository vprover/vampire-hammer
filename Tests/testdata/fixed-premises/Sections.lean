import FixedPremiseEval

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.decomposeGoals false

universe u v

theorem fixedSectionPremises {I : Type u} {B : I → Type v} (_i : I)
    (f : (i : I) → B i) (P Q : ((i : I) → B i) → Prop)
    (all : ∀ g, P g) (step : ∀ g, P g → Q g) : Q f := by
  fixed_premises [all, step] using step f (all f)
