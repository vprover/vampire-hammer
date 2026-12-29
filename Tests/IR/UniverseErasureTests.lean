import VampireHammer

open Lean Meta Elab Tactic

namespace UniverseErasureTests

universe u v
axiom R {α : Type u} {β : Type v} : α → β → Prop
axiom same {α β : Type u} (a : α) (b : β) : R a b
axiom independent {α : Type u} {β : Type v} (a : α) (b : β) : R a b

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.irAlternativeAttempt false
set_option vampire.directProof false
set_option vampire.timeLimit 3
set_option vampire.decomposeGoals false
set_option vampire.irAlignDefinitions false

-- The erased TF1 input admits R A B a b. A fixes u to zero, so B
-- cannot instantiate the second binder. No proof may escape to Lean.
private def checkMismatch (erased : Bool) : TacticM Unit := do
  let traces ← getTraceState
  let saved ← saveState
  try
    let .error e ← observing (withOptions (·.setBool `trace.vampire.routes true) do
      evalTactic (← `(tactic| vampire only [same]))) | throwError "accepted mismatched arguments"
    if e.isInterrupt || e.isRuntime then throw e
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    unless messages.any (·.contains "universe mismatch for candidate") do
      throwError "expected Lean to reject the mismatched instance: {messages}"
    unless messages.any (·.contains "focused route/tf1/ground/tf0") == erased do
      throwError "unexpected erased search and ground replay: {messages}"
  finally
    saved.restore
    setTraceState traces

example {A : Type} {B : Type 1} (a : A) (b : B) : R a b := by
  run_tac checkMismatch true
  exact independent a b

set_option vampire.irEraseUniverses false in
example {A : Type} {B : Type 1} (a : A) (b : B) : R a b := by
  run_tac checkMismatch false
  exact independent a b

set_option vampire.irGroundUniverses true in
example {A : Type} {B : Type 1} (a : A) (b : B) : R a b := by
  run_tac checkMismatch false
  exact independent a b

example {A B : Type 1} (a : A) (b : B) : R a b := by
  vampire only [same]

example {A : Type} {B : Type 1} (a : A) (b : B) : R a b := by
  vampire only [same, independent]

-- Each application gets fresh level variables, even within a single proof.
example {A : Type} {B : Type 1} (a : A) (b : B) : R a a ∧ R b b := by
  vampire only [same]

end UniverseErasureTests
