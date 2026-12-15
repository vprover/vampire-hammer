import VampireHammer.Export.CoercionNormalization
import VampireHammer

open Lean Meta Elab VampireHammer

private structure FreshMap where
  run : Nat → Nat
  cert : run 0 = 0

private instance : CoeFun FreshMap (fun _ => Nat → Nat) := ⟨FreshMap.run⟩

private structure LossyMap where
  run : Nat → Nat
  tag : Nat

private instance : CoeFun LossyMap (fun _ => Nat → Nat) := ⟨LossyMap.run⟩

@[instance_reducible] private def constantView : CoeFun FreshMap (fun _ => Nat → Nat) := ⟨fun _ _ => 0⟩

private theorem observed (x : FreshMap) (i : Nat) : x i = x i := rfl
private theorem projectionObserved (x : FreshMap) : x.run = x.run := rfl
private theorem lossyObserved (x : LossyMap) (i : Nat) : x i = x i := rfl
private theorem alternateObserved (x : FreshMap) (i : Nat) :
    (@CoeFun.coe FreshMap (fun _ => Nat → Nat) constantView x i) =
      (@CoeFun.coe FreshMap (fun _ => Nat → Nat) constantView x i) := rfl

private structure FixedDependentMap where
  run : (n : Nat) → Fin (n + 1)
  cert : (run 0).val = 0

private class DependentReceiver where
  run : (n : Nat) → Fin (n + 1)
  cert : True

private theorem nestedDependentObserved (x : FixedDependentMap) (i : Nat) :
    x.run i = x.run i := rfl

private theorem dependentObserved (x : DependentReceiver) (i : Nat) :
    @DependentReceiver.run x i = @DependentReceiver.run x i := rfl

private def lawsOf (name : Name) : MetaM (Array Lemma) := do
  let proof := mkConst name
  Export.CoercionNormalization.coercionLaws #[⟨⟨proof, ← inferType proof, .leaf name.toString⟩, #[]⟩]

run_meta Term.TermElabM.run' do
  for name in [``observed, ``projectionObserved, ``nestedDependentObserved] do
    let laws ← lawsOf name
    unless laws.size == 2 do throwError "expected injectivity and pointwise extensionality for {name}"
    for law in laws do
      Meta.check law.proof
      unless ← isDefEq (← inferType law.proof) law.type do
        throwError "invalid exported coercion evidence"
  for name in [``lossyObserved, ``alternateObserved, ``dependentObserved] do
    unless (← lawsOf name).isEmpty do throwError "inferred an unsupported injectivity law: {name}"

-- This route exports the observed coercion law and replays its certificate.
set_option vampire.directProof false in
set_option vampire.focusedSearch false in
set_option vampire.decomposeGoals false in
set_option vampire.cache false in
set_option vampire.parallel false in
set_option vampire.use_portfolio false in
set_option vampire.timeLimit 3 in
example (x y : FreshMap) (pointwise : ∀ i, x i = y i) : x = y := by
  vampire only [pointwise]
