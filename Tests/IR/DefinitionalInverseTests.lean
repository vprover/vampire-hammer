import VampireHammer.Export.DefinitionAlignment

open Lean Meta VampireHammer VampireHammer.Export.DefinitionAlignment

namespace DefinitionalInverseTests

private structure Wrapper where
  value : Nat

private def wrap (n : Nat) : Wrapper := ⟨n⟩
private def unwrap (w : Wrapper) : Nat := w.value
private theorem nested (n : Nat) : unwrap (wrap n) = unwrap (wrap n) := rfl
private theorem separate (w : Wrapper) (n : Nat) :
    unwrap w = unwrap w ∧ wrap n = wrap n := ⟨rfl, rfl⟩
private theorem cancel (n : Nat) : unwrap (wrap n) = n := rfl
private theorem injective (x y : Wrapper) : unwrap x = unwrap y → x = y := by
  cases x
  cases y
  exact congrArg Wrapper.mk

private opaque unrelated : Nat → Nat → Nat → Nat

private def lawsOf (facts : Array Lemma) : MetaM (Array Expr) := do
  let laws ← definitionalInverses facts
  for law in laws do
    if law.type.hasMVar || law.proof.hasMVar || law.proof.hasLooseBVars then
      throwError "ill-scoped inverse {law.type}"
    Meta.check law.proof
    unless ← isDefEq (← inferType law.proof) law.type do
      throwError "incorrect certificate for {law.type}"
  return laws.map (·.type)

run_meta do
  let expected := (← getConstInfo ``cancel).type
  let projection := (← getConstInfo ``injective).type
  let nested ← Lemma.ofConst ``nested (.leaf "nested")
  let separate ← Lemma.ofConst ``separate (.leaf "separate")
  -- Exhaust the original 32 function slots before encountering the
  -- actual composition. Its argument is bound by the source theorem.
  let mut facts := #[]
  for i in [:32] do
    let x := mkApp3 (mkConst ``unrelated) (mkRawNatLit i) (mkRawNatLit 0) (mkRawNatLit 0)
    let proof ← mkEqRefl x
    facts := facts.push ({ proof, type := ← inferType proof, deriv := .leaf "noise", params := #[] } : Lemma)
  let laws ← lawsOf (facts ++ #[separate, nested, nested])
  unless laws[0]? == some expected && (laws.filter (· == expected)).size == 1 do
    throwError "the observed cancellation should be first and unique, got {laws}"
  unless laws.contains projection do throwError "lost the projection injectivity law"
  -- The curried prefix unrelated i does not occur on its own. Counting
  -- it as another candidate would exhaust the slots before separate.
  let fallback ← lawsOf (facts.extract 0 16 ++ #[separate])
  unless fallback.contains expected && fallback.contains projection do
    throwError "lost the inverse between separately applied functions"

-- The result has the right type but the composition does not cancel.
private theorem mismatch (n : Nat) :
    Nat.succ (Nat.succ n) = Nat.succ (Nat.succ n) := rfl

run_meta do
  let facts := #[← Lemma.ofConst ``mismatch (.leaf "mismatch")]
  unless (← lawsOf facts).isEmpty do throwError "accepted a non-inverse pair"

-- The two uses of a polymorphic function have different signatures.
private def pairSwap {α β} (p : α × β) : β × α := (p.2, p.1)
private theorem twice (p : Nat × Bool) : pairSwap (pairSwap p) = p := rfl
private theorem boundFn (f : Nat → Nat) (x : Nat) : f (f x) = f (f x) := rfl

run_meta do
  let lemma ← Lemma.ofConst ``twice (.leaf "polymorphic")
  let laws ← lawsOf #[lemma]
  unless laws[0]? == some lemma.type do throwError "lost the observed type instantiation"
  let bound ← Lemma.ofConst ``boundFn (.leaf "bound")
  unless (← lawsOf #[bound]).isEmpty do throwError "exported a locally quantified function"

end DefinitionalInverseTests
