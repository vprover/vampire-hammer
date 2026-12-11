import FixedPremiseEval

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.decomposeGoals false

namespace FixedPremiseExamples

axiom A : (n : Nat) → Fin n → Prop
axiom B : (n : Nat) → Fin n → Prop
axiom C : (n : Nat) → Fin n → Prop
axiom goal : Prop
axiom x : Fin 1
axiom start : A 1 x
axiom ab (n : Nat) (y : Fin n) : A n y → B n y
axiom bc (n : Nat) (y : Fin n) : B n y → C n y
axiom done (n : Nat) (y : Fin n) : C n y → goal

theorem referenceChain : goal := done 1 x (bc 1 x (ab 1 x start))

fixed_premise_declaration referenceChain [done, bc, ab, start]

theorem future : goal := referenceChain

/-- error: premise FixedPremiseExamples.future was not available at FixedPremiseExamples.referenceChain -/
#guard_msgs (error) in
fixed_premise_declaration referenceChain [future]

end FixedPremiseExamples
