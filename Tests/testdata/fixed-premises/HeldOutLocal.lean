import FixedPremiseEval

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"

open Lean Meta Elab Tactic FixedPremiseEval

namespace FixedPremiseExamples

axiom A : Nat → Prop
axiom B : Nat → Prop
axiom transfer (n : Nat) : A n → B n

theorem boundHypothesis {n : Nat} (h₁ : A n) : B n := transfer n h₁

fixed_premise_declaration boundHypothesis [transfer, h₁]

private theorem leakedBoundHypothesis {n : Nat} (h₁ : A n) : B n :=
  boundHypothesis h₁

example : True := by
  run_tac do
    let expectRejection (proof : Expr) : MetaM Unit := do
      let rejected ← try
        auditHeldOutProof proof ``boundHypothesis
        pure false
      catch _ => pure true
      unless rejected do throwError "held-out audit accepted a leaking proof"
    expectRejection (mkConst ``boundHypothesis)
    expectRejection (mkConst ``leakedBoundHypothesis)
    expectRejection (mkConst ``sorryAx [.zero])
  trivial

axiom indexedPremise {n : Nat} (h : A n) : Prop
axiom indexedData {n : Nat} (h : A n) : Type
axiom useData {n : Nat} (h : A n) : indexedData h → True

example {n : Nat} (excluded : A n) (selected : indexedPremise excluded)
    (data : indexedData excluded) : True := by
  run_tac withMainContext do
    let lookup (name : Name) : MetaM Expr := do
      let some decl := (← getLCtx).findFromUserName? name
        | throwError "expected local fixture declaration {name}"
      return decl.toExpr
    let proof ← lookup `excluded
    let selected ← lookup `selected
    let data ← lookup `data
    let target ← getMainTarget
    let rejected ← try
      auditLocalProof proof target #[]
      pure false
    catch _ => pure true
    unless rejected do throwError "held-out audit accepted an excluded local hypothesis"
    auditLocalProof proof target #[selected.fvarId!]
    auditLocalProof proof (← inferType selected) #[]
    auditLocalProof (← mkAppM ``useData #[proof, data]) target #[]
  exact useData excluded data

end FixedPremiseExamples
