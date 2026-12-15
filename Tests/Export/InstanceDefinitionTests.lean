import VampireHammer

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.timeLimit 10

/-! A local order instance defined by a formula. `≤` stays a TF0 symbol; its
definition is exported as `∀ a b, a ≤ b ↔ …`, and the constructors occurring
there contribute distinctness laws. -/

inductive Val where
  | Low | High | X | Z

namespace Val

instance : LE Val where
  le a b := a = b ∨ a = .Low ∨ b = .High

instance : LT Val where
  lt a b := a ≤ b ∧ ¬ b ≤ a

set_option vampire.outputPath "artifacts/instance-definition-refl.p" in
theorem le_refl' (a : Val) : a ≤ a := by vampire

set_option vampire.outputPath "artifacts/instance-definition-trans.p" in
theorem le_trans' (a b c : Val) : a ≤ b → b ≤ c → a ≤ c := by vampire

set_option vampire.outputPath "artifacts/instance-definition-antisymm.p" in
theorem le_antisymm' (a b : Val) : a ≤ b → b ≤ a → a = b := by vampire

-- `<` is defined through `≤`; both definitions are added.
set_option vampire.outputPath "artifacts/instance-definition-lt.p" in
theorem low_lt_x : Val.Low < Val.X := by vampire

#print axioms le_trans'

end Val

open Lean Elab Command Meta
open VampireHammer.IR

namespace InstanceDefinitionEquations

private def namespacedOperation.helper (n : Nat) := n + 1
private def namespacedOperation (n : Nat) := namespacedOperation.helper n

def recursiveOperation : Nat → Nat
  | 0 => 0
  | n + 1 => recursiveOperation n + 1

mutual
  private def recursiveEven : Nat → Bool
    | 0 => true
    | n + 1 => recursiveOdd n
  private def recursiveOdd : Nat → Bool
    | 0 => false
    | n + 1 => recursiveEven n
end

run_cmd liftTermElabM do
  let env ← getEnv
  let some #[equation@(.definition _)] := Instances.existingEquations? env ``namespacedOperation
    | throwError "expected the defining equation through the namespaced helper"
  let (proof, statement) ← equation.instantiate
  unless ← isDefEq (← inferType proof) statement do
    throwError "the namespaced helper equation did not typecheck"
  for name in #[``recursiveOperation, ``recursiveEven, ``recursiveOdd] do
    if let some equations := Instances.existingEquations? env name then
      if equations.any (fun | .definition _ => true | .theorem _ => false) then
        throwError "unexpected raw defining equation for {name}"

run_cmd liftTermElabM do
  let some #[_, _] ← getEqnsFor? ``recursiveOperation
    | throwError "expected Lean to generate both constructor equations"
  let some #[.theorem _, .theorem _] := Instances.existingEquations? (← getEnv) ``recursiveOperation
    | throwError "expected both realized constructor equations"

end InstanceDefinitionEquations

