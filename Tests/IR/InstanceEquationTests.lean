import VampireHammer.IR.Instances

open Lean Meta VampireHammer.IR

namespace InstanceEquationTests

-- The values coincide, but the two OfNat dictionaries have different indices.
structure Carrier (α : Type) where
  val : α

instance {α : Type} [Inhabited α] : Zero (Carrier α) := ⟨⟨default⟩⟩
instance {α : Type} [Inhabited α] : One (Carrier α) := ⟨⟨default⟩⟩

private theorem numEq {α : Type} [Inhabited α] : (0 : Carrier α) = 1 := rfl
private theorem numGoal : (0 : Carrier Nat) = 0 := rfl

-- Checking only the argument types is insufficient. These two dictionaries
-- have the same type and return the same value but have different tags.
class Reading (α : Type) where
  val : α
  tag : Nat

private abbrev reading (α : Type) [Inhabited α] (n : Nat) : Reading α := ⟨default, n⟩

private theorem readEq {α : Type} [Inhabited α] :
    @Reading.val α (reading α 0) = @Reading.val α (reading α 1) := rfl
private theorem readGoal :
    @Reading.val Nat (reading Nat 0) = @Reading.val Nat (reading Nat 0) := rfl

private def checkEquations (names : Array Name) : MetaM Unit := do
  let facts ← names.mapM fun n => do
    let proof := mkConst n
    return ({ name := n, statement := ← inferType proof, proof? := some proof } : Source)
  let eqs ← Instances.instanceEquations facts []
  if eqs.isEmpty then throwError "expected the valid value equality"
  for eq in eqs do
    let some proof := eq.proof? | throwError "missing equation proof"
    check eq.statement
    check proof
    unless ← isDefEq (← inferType proof) eq.statement do throwError "wrong proof"
    if let .error _ := Kernel.check (← getEnv) {} proof then
      throwError "kernel rejected the instance equation {eq.statement}"

run_meta do
  checkEquations #[``numEq, ``numGoal]
  checkEquations #[``readEq, ``readGoal]

end InstanceEquationTests
