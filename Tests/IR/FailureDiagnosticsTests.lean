import VampireHammer

open Lean Elab Tactic

declare_syntax_cat failureWithout
syntax " without " str : failureWithout

/-- Check the exception that an ordinary tactic call would display. -/
elab "check_failure " expected:str+ unexpected:(failureWithout)? " in " tactic:tacticSeq : tactic => do
  let saved ← saveState
  let failure ← Term.withoutErrToSorry <| withoutRecover <|
    tryCatchRuntimeEx (do
      evalTactic tactic
      pure none) (pure ∘ some)
  saved.restore
  let some failure := failure | throwError "expected the tactic to fail"
  let message ← failure.toMessageData.toString
  for part in expected do
    unless message.contains part.getString.toSlice do
      throwError "expected {part.getString} in the tactic error:{indentD message}"
  if let some stx := unexpected then
    let `(failureWithout| without $text:str) := stx | throwUnsupportedSyntax
    if message.contains text.getString.toSlice then
      throwError "unexpected {text} in the tactic error:{indentD message}"

set_option vampire.executable "Tests/testdata/scripts/failure-diagnostics-vampire.sh"
set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.datatypes false
set_option vampire.parallel false
set_option vampire.use_portfolio false

-- These cases use default tracing and exercise the error shown by `vampire`.
example (p : Prop) (h : p) : p := by
  check_failure "Vampire timed out (SZS status Timeout)" in
    vampire only [h] (irOptions := "--random_seed 17")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire found a model of the exported problem (SZS status Satisfiable)"
    "Every Vampire search returned a model."
    "The Lean statement may fail under its hypotheses, or the export may be too weak"
    "Check for a counterexample and inspect the premises and definitions with vampire_export"
    without "timed out" in
    vampire only [h] (irOptions := "--random_seed 18")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire ended the search without a refutation (SZS status GaveUp)"
    without "timed out" in
    vampire only [h] (irOptions := "--random_seed 19")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire process failed" "mock process error" without "without a refutation" in
    vampire only [h] (irOptions := "--random_seed 20")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire process failed" in
    vampire only [h] (executable := "Tests/testdata/scripts/missing-vampire")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire reported a refutation (SZS status Theorem), but proof decoding failed"
    without "without a refutation" in
    vampire only [h] (irOptions := "--random_seed 21")
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "Vampire reported a refutation (SZS status Theorem), but Lean replay failed"
    without "proof decoding failed" in
    vampire only [h] (irOptions := "--random_seed 23")
  exact h

-- Trigger Lean's actual heartbeat exception while elaborating a selected
-- premise, with a local budget so the check can inspect the resulting error.
elab "heartbeat_premise" : term =>
  Core.withCurrHeartbeats do
    IO.addHeartbeats 1001
    Core.checkMaxHeartbeatsCore "premise fixture" `maxHeartbeats 1000
    throwError "the premise heartbeat limit should have been exhausted"

example (p : Prop) (h : p) : p := by
  check_failure "Preprocessing exhausted Lean's heartbeat limit during premise selection"
    "maximum number of heartbeats" without "Vampire timed out" in
    vampire only [heartbeat_premise]
  exact h

example (p : Prop) (h : p) : p := by
  check_failure "premise selection" "Unknown identifier" without "heartbeat" in
    vampire only [unknown_diagnostic_premise]
  exact h

-- A deliberately low Lean budget runs out while preprocessing ordinary premises.
/-- Preprocessing exhausted Lean's heartbeat limit during -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 100 in
example (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat)
    (h0 : f0 0 = 0) (h1 : f1 0 = 0) (h2 : f2 0 = 0) (h3 : f3 0 = 0) (h4 : f4 0 = 0)
    (h5 : f5 0 = 0) (h6 : f6 0 = 0) (h7 : f7 0 = 0) (h8 : f8 0 = 0) (h9 : f9 0 = 0) :
    f0 0 = 0 := by
  vampire only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g, P g) : P f := by
  check_failure "Vampire timed out (SZS status Timeout)"
    "Vampire found a model of the exported problem (SZS status Satisfiable)"
    without "The Lean statement may fail" in
    vampire only [h] (irOptions := "--random_seed 22")
  exact h f

example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g, P g) : P f := by
  check_failure "Vampire found a model of the exported problem (SZS status Satisfiable)"
    "The Lean statement may fail under its hypotheses, or the export may be too weak" in
    vampire only [h] (irOptions := "--random_seed 18")
  exact h f

-- A slice whose allowance is too small to launch contributes no search result.
example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g, P g) : P f := by
  check_failure "search budget exhausted before another Vampire run"
    "SZS status Satisfiable" "SZS status CounterSatisfiable"
    "Every Vampire search returned a model." in
    vampire only [h] (timeLimit := 5) (sliceHoFirst := 1) (irOptions := "--random_seed 26")
  exact h f

-- A late higher-order slice gives up with abstraction, then reuses a model
-- verdict for the original strategy. The earlier GaveUp still matters.
example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g, P g) : P f := by
  check_failure "Vampire found a model of the exported problem (SZS status Satisfiable)"
    "Vampire ended the search without a refutation (SZS status GaveUp)"
    without "The Lean statement may fail" in
    vampire only [h] (irOptions := "--random_seed 24")
  exact h f

private axiom diagnosticWrap {α : Type u} : α → α
private axiom diagnosticWrapEq {α : Type u} (x : α) : diagnosticWrap x = x

-- A TF1 refutation report requires a fresh proof at ground types. The ground
-- search can return a model even though the earlier status was a refutation.
set_option vampire.irProofDirectedGrounding false in
example {α : Type u} (x : α) (m : Nat) : (diagnosticWrap x, diagnosticWrap m) = (x, m) := by
  check_failure "/ground/tf0: Vampire found a model of the exported problem (SZS status Satisfiable)"
    without "The Lean statement may fail" in
    vampire only [diagnosticWrapEq] (irOptions := "--random_seed 25")
  rw [diagnosticWrapEq, diagnosticWrapEq]
