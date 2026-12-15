import VampireHammer

open Lean Meta Elab Tactic

namespace SelectedInstanceFieldTests

set_option vampire.executable "/no-vampire-for-projection-tests"
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.focusedSearch false
set_option vampire.cache false

class Acts (α : Type) where
  act : α → α
  cancel (x : α) : act (act x) = x

class Strong (α : Type) extends Acts α where
  commute (x : α) : act x = x

-- Opting in cannot supply unselected local instances.
example {α : Type} [Strong α] (x : α) : Acts.act (Acts.act x) = x := by
  fail_if_success vampire only [*]
  fail_if_success vampire only [] (projectLocalInstances := true)
  vampire only [*] (projectLocalInstances := true)

-- Projection must not discover library instances or use an ordinary value
-- whose type happens to be a class.
example {α : Type} (s : Acts α) (x : α) :
    @Acts.act α s (@Acts.act α s x) = x := by
  fail_if_success vampire only [*] (projectLocalInstances := true)
  exact @Acts.cancel α s x

-- Both the inherited and the direct fields have checked proof terms.
example {α : Type} [Strong α] (x : α) : Acts.act x = x := by
  run_tac
    let laws ← VampireHammer.Export.Internal.selectedInstanceLaws none
    unless laws.size == 2 do throwError "expected two instance laws, got {laws.size}"
    for law in laws do
      check law.proof
      unless ← isDefEq (← inferType law.proof) law.type do throwError "wrong projected law"
  vampire only [*] (projectLocalInstances := true)

end SelectedInstanceFieldTests
