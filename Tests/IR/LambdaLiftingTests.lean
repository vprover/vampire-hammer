import VampireHammer.IR.Frontend

open Lean Meta VampireHammer.IR

namespace LambdaLiftingTests

-- The two lambdas close to the same term. Only the inner one takes a
-- captured argument in the first-order signature.
private theorem nested :
    (fun x _ : Nat => x) = (fun x _ : Nat => x) := rfl

-- Both closures capture one variable, but at different binder depths.
private theorem captured (x y : Nat) :
    (fun _ : Nat => x) = (fun _ : Nat => x) ∧
    (fun _ : Nat => y) = (fun _ : Nat => y) := ⟨rfl, rfl⟩

-- Three identical closed terms, now with a type parameter and a
-- predicate result. The inner predicate captures both enclosing binders.
private theorem relation (α : Type) :
    (fun x y z : α => x = y ∧ y = z) = (fun x y z : α => x = y ∧ y = z) := rfl

-- Renaming a type parameter is immaterial. Changing its universe
-- changes the Lean meaning of the equalities inside the lambda.
private theorem renamed (β : Type) :
    (fun x y z : β => x = y ∧ y = z) = (fun x y z : β => x = y ∧ y = z) := rfl

private theorem higher (α : Type 1) :
    (fun x y z : α => x = y ∧ y = z) = (fun x y z : α => x = y ∧ y = z) := rfl

private def checkLifting (names : Array Name) (dialect : Dialect)
    (captures : Array Nat) : MetaM Unit := do
  let sources ← names.mapM fun name => do
    let proof := mkConst name
    return ({ name, statement := ← inferType proof, proof? := some proof } : Source)
  let t ← translateInOrder sources
  unless t.rejected.isEmpty do throwError "expected every lambda to translate"
  let some encoded ← Encoding.encode t.problem | throwError "missing first-order encoding"
  let .ok _ := encoded.toTPTP dialect | throwError "could not render {dialect}"
  let lifts := encoded.sig.consts.filter (·.name.startsWith "lam")
  let arities := lifts.map (·.type.unArrows.1.length)
  unless arities == captures do
    throwError "expected capture counts {captures}, got {arities}"
  for fact in encoded.facts do
    let some proof := fact.proof? | throwError "missing proof of {fact.name}"
    Meta.check proof
    let statement ← encoded.sig.interpFact fact
    Meta.check statement
    unless ← isDefEq (← inferType proof) statement do
      throwError "proof does not match the encoded fact {fact.name}"

run_meta checkLifting #[``nested] .tf0 #[0, 1]
run_meta checkLifting #[``captured] .tf0 #[1]
run_meta checkLifting #[``nested, ``captured] .tf0 #[0, 1]
run_meta checkLifting #[``captured, ``nested] .tf0 #[1, 0]
run_meta checkLifting #[``relation, ``renamed] .tf1 #[0, 1, 2]
run_meta checkLifting #[``relation, ``higher] .tf1 #[0, 1, 2, 0, 1, 2]

end LambdaLiftingTests
