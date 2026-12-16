import VampireHammer

open Lean Meta Elab Tactic VampireHammer Backend

namespace SkolemPermutationTests

-- The certificate lists X0, X1. The higher-order step applies sK to X1, X0.
-- Go through the replay handler so that no fallback can hide a failure.
private def replayPermutation (p h : Expr) : MetaM (Expr × Expr) := do
  let some prenex ← BackendSkolemization.existsPrenex h #["X2"]
    | throwError "expected a prenex witness"
  let some (witness, _) ← BackendSkolemization.chooseWitness prenex.proof
    | throwError "expected a Skolem function"
  forallBoundedTelescope (← inferType witness) (some 2) fun xs _ => do
    let x := xs[0]!
    let y := xs[1]!
    let value ← mkLambdaFVars #[y, x] (mkApp2 witness x y)
    withLetDecl `sK (← inferType value) value fun sk => do
      let parent : ParentProof := {
        parent := ⟨"f0"⟩, binders := #[], existentialVariables := #["X2"], componentBinders := #[]
        target := ← inferType h, clauseForm := false, clauseLiterals? := none
        cnfCandidates := pure none, proof := h }
      let info : SkolemizationInfo := ⟨#[⟨"X2", "sK", #["X0", "X1"]⟩]⟩
      let target ← mkForallFVars xs (mkApp3 p x y (mkApp2 sk y x))
      let input : RuleInput := {
        step := { name := "f1", binders := #[], parents := #[parent.parent]
                  sourceFact? := none, inference? := none }
        target, parents := #[parent], sourceProof? := none, clauseLiterals? := none
        sourceFVars := #[], symbols := ({} : Std.HashMap String Expr).insert "sK" sk }
      let some result ← skolemize input info | throwError "reversed Skolem arguments failed"
      check result
      unless ← isDefEq (← inferType result) target do throwError "incorrect conclusion"
      -- The actual occurrence has the right types but ignores the second
      -- argument. Checking only the declaration of sK would miss this.
      let bad ← mkForallFVars xs (mkApp3 p x y (mkApp2 sk y (mkNatLit 0)))
      if (← skolemize { input with target := bad } info).isSome then
        throwError "accepted a different Skolem occurrence"
      return (witness, ← mkLetFVars #[sk] result)

private def useReplayedProof : TacticM Unit := withMainContext do
  let (fn, proof) ← replayPermutation (← getFVarFromUserName `p) (← getFVarFromUserName `_h)
  let .app _ pred ← getMainTarget | throwError "expected existential goal"
  closeMainGoal `useReplayedProof (← mkAppOptM ``Exists.intro #[none, pred, fn, proof])

example (p : Nat → Bool → Nat → Prop) (_h : ∀ x y, ∃ z, p x y z) :
    ∃ f : Nat → Bool → Nat, ∀ x y, p x y (f x y) := by
  run_tac useReplayedProof

example (p : Nat → Nat → Nat → Prop) (_h : ∀ x y, ∃ z, p x y z) :
    ∃ f : Nat → Nat → Nat, ∀ x y, p x y (f x y) := by
  run_tac useReplayedProof

end SkolemPermutationTests
