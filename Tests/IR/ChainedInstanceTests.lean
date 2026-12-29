import VampireHammer.IR.Instances

open Lean Meta VampireHammer.IR

namespace ChainedInstanceTests

class Ops (α : Type) where
  value : α

instance : Ops Nat := ⟨0⟩
axiom f {α : Type} [Ops α] : α → α
axiom g {α : Type} [Ops α] : α → α
axiom h {α : Type} [Ops α] : α → α
axiom other {α : Type} [Ops α] : α → α
axiom fg {α : Type} [Ops α] (x : α) : f x = g x
axiom gh {α : Type} [Ops α] (x : α) : g x = h x
axiom last {α : Type} [Ops α] (x : α) : h x = x
axiom disconnected {α : Type} [Ops α] (x : α) : other x = x
axiom observed : f 0 = 0

-- No ground occurrence of g or h is available initially. The instance
-- for last must come through gh and fg, irrespective of source order.
run_meta do
  for names in [#[``last, ``gh, ``fg], #[``fg, ``gh, ``last]] do
    let sources ← (names ++ #[``disconnected, ``observed]).mapM fun name => do
      return ({name, statement := (← getConstInfo name).type, proof? := some (mkConst name)} : Source)
    let result ← Instances.monomorphize sources [] (typeFallback := fun _ => true)
    unless result.size == sources.size do throwError "unexpected number of specializations"
    for src in sources, out in result do
      let some proof := out.proof? | throwError "missing proof"
      check proof
      unless ← isDefEq (← inferType proof) out.statement do throwError "invalid instance proof"
      if names.contains src.name then
        unless proof.getAppFn.isConstOf src.name && proof.getAppArgs[0]? == some (mkConst ``Nat) do
          throwError "did not specialize {src.name} in place: {proof}"
      else
        unless src.statement == out.statement do throwError "unrelated rule changed"
    let limited ← Instances.monomorphize sources [] (typeFallback := (· == ``fg))
    unless limited.any (·.name == ``gh) do throwError "retried a non-selected law"

end ChainedInstanceTests
