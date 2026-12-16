import VampireHammer

open Lean Meta Elab Tactic

namespace SelectedRecordFieldTests

set_option vampire.executable "/no-vampire-for-record-tests"
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.focusedSearch false
set_option vampire.cache false

def Involutive {α : Type} (f : α → α) : Prop := ∀ x, f (f x) = x

structure Action (α : Type) where
  act : α → α
  cancel : Involutive act

structure Extended (α : Type) extends Action α where
  fixed (x : α) : act x = x

-- The two switches are independent. An explicit theorem without the
-- wildcard does not supply proof fields of unrelated data arguments.
example {α : Type} (s : Extended α) (x : α) : s.act x = x := by
  fail_if_success vampire only [*]
  fail_if_success vampire only [*] (projectLocalInstances := true)
  fail_if_success vampire only [] (projectLocalStructures := true)
  fail_if_success vampire only [True.intro] (projectLocalStructures := true)
  vampire only [*] (projectLocalStructures := true)

-- An inherited field whose type is a defined property must expose the
-- quantifier, and the original projection must still check at that type.
example {α : Type} (s : Extended α) (x : α) : s.act (s.act x) = x := by
  run_tac
    let laws ← VampireHammer.Export.Internal.selectedRecordLaws none
    unless laws.size == 2 do throwError "expected two laws, got {laws.size}"
    for law in laws do
      check law.proof
      unless law.type.isForall && (← isDefEq (← inferType law.proof) law.type) do
        throwError "invalid projected record law"
  exact s.cancel x

class Flip (α : Type) where
  f : α → α
  involutive (x : α) : f (f x) = x

example {α : Type} [Flip α] (x : α) : Flip.f (Flip.f x) = x := by
  fail_if_success vampire only [*] (projectLocalStructures := true)
  vampire only [*] (projectLocalInstances := true) (projectLocalStructures := true)

-- An ordinary argument can have a class type without being an instance.
example {α : Type} (s : Flip α) (x : α) :
    @Flip.f α s (@Flip.f α s x) = x := by
  fail_if_success vampire only [*] (projectLocalInstances := true)
  vampire only [*] (projectLocalStructures := true)

-- Do not project conjunction hypotheses, let-bound records, or values
-- that can be found only by consulting the global instance index.
example (p q : Prop) (h : p ∧ q) : p := by
  let s : Action Nat := ⟨id, fun _ => rfl⟩
  run_tac
    unless (← VampireHammer.Export.Internal.selectedRecordLaws none).isEmpty do
      throwError "unexpected proof fields from a proposition or local definition"
  exact h.1

end SelectedRecordFieldTests
