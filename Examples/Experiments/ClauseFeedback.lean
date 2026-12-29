import VampireHammer

/-!
Run `lake build vampireFeedback` and then
`lake lean Examples/Experiments/ClauseFeedback.lean`.

The only fact about `p` requires a double reversal. Without the library
identity, the export has a model. Resolving the negative goal against `step`
exposes `xs.reverse.reverse ≠ xs`. The candidates include `List.reverse_reverse`
and `List.reverse_eq_iff`, or `List.reverseAux_reverseAux_nil` after unfolding
`List.reverse`. Let Vampire decide which ones to use. Keep the
same search budget and premise settings in both arms.
-/

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.timeLimit 4
set_option vampire.focusedSearch true
set_option vampire.directProof false
set_option vampire.attributeLemmas false
set_option vampire.siblingLemmas false
set_option vampire.suggestedLemmas 0
set_option vampire.tacticOracles false
set_option vampire.datatypes false
set_option vampire.irAlignDefinitions false
set_option trace.vampire.premises true
set_option trace.vampire.routes true

namespace ClauseFeedbackExample

theorem recovered (xs : List Nat) (p : List Nat → Prop)
    (step : ∀ a, a.reverse.reverse = a → p a) : p xs := by
  fail_if_success vampire [step]
  fail_if_success vampire only (clauseFeedback := true) [step]
  vampire (clauseFeedback := true) (feedbackLemmas := 8) [step]

#print axioms recovered

run_meta do
  let .thmInfo info ← Lean.getConstInfo ``recovered | throwError "expected a checked proof"
  let used ← VampireHammer.FactReporting.usedFacts info.value
  let feedback := used.filter (fun (origin, _) => origin.startsWith "clause feedback lemma ")
  if feedback.isEmpty then throwError "the checked proof used no retrieved theorem"
  Lean.logInfo m!"Feedback used by the checked proof: {feedback.map Prod.snd}"

-- A proof found by the probe itself must also replay directly.
local macro "tryFeedback" : tactic =>
  `(tactic| vampire (clauseFeedback := true) (focusedSearch := false) [*])

theorem immediate (P Q : Prop) (h : P) (step : P → Q) : Q := by
  tryFeedback

end ClauseFeedbackExample

/-!
A failed search can also reach the time limit. Backward resolution from
`¬reachable x` keeps producing larger terms. The probe should expose `left`,
retrieve `reachableLeft` and let the next portfolio prove the goal.
-/
namespace TimeoutExample

set_option vampire.feedbackSeconds 1
set_option vampire.focusedSearch false
set_option vampire.autoUnfold false
set_option vampire.unfoldingPlan false

opaque left : Nat → Nat := fun n => n + 1
opaque right : Nat → Nat := fun n => n + 2
def reachable (k : Nat) : Prop := ∃ n, left n = k
theorem reachableLeft (n : Nat) : reachable (left n) := ⟨n, rfl⟩

theorem recovered (x z : Nat) (L : ∀ n, reachable (left n) → reachable n)
    (_R : ∀ n, reachable (right n) → reachable n) (_start : reachable z) : reachable x := by
  vampire (clauseFeedback := true) [L, _R, _start]

#print axioms recovered

end TimeoutExample
