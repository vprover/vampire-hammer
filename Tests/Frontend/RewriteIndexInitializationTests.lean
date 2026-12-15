import VampireHammer

/-! Run with Lean `-j 1`. The processor budget below controls the hammer's
dedicated workers independently of the size of Lean's task pool. -/

open Lean Elab Tactic

namespace RewriteIndexInitializationTests

set_option vampire.cache false
set_option vampire.executable "no-vampire-for-index-tests"
set_option vampire.timeLimit 10
set_option vampire.parallel true

-- Check the route, rather than a machine-dependent time threshold.
elab "index_route " processors:num expected:str tactic:tactic : tactic => do
  let saved ← getTraceState
  try
    setTraceState {}
    withOptions (fun opts =>
      let opts := VampireHammer.Export.Internal.Processors.withBudget opts processors.getNat
      (opts.setBool `trace.vampire.premises true).setBool `trace.vampire.routes true)
      (evalTactic tactic)
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    let prepared := messages.any (·.contains "preparing the imported rewrite index")
    let raced := messages.any (·.contains "racing goal decomposition")
    let early := messages.any (·.contains "closed the goal before premise indexing")
    let expectedRoute := match expected.getString with
      | "focused" => !prepared && !raced && !early &&
          messages.any (·.contains "focused route closed the goal in Lean")
      | "early" => !prepared && !raced && early
      | "unprepared race" => !prepared && raced && !early
      | "prepared race" => prepared && raced && !early
      | _ => false
    unless expectedRoute do
      throwError "expected {expected.getString}, got {messages}"
  finally
    setTraceState saved

-- Neither a one-processor budget nor parallel=false should warm the index.
example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 1 "focused" vampire [h]

example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 4 "focused" vampire (parallel := false) [h]

-- A short sequential search skips the focused route. The wide export would
-- query the imported index at `x + 1`, even for this reflexive goal.
example (x : Nat) : x + 1 = x + 1 := by
  index_route 1 "early" vampire (parallel := false) (timeLimit := 1) []

example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 4 "early" vampire [h]

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  index_route 4 "early" vampire [hp, hq]

-- Only selected facts, with the caller's direct-proof settings.
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  fail_if_success vampire (parallel := false) (focusedSearch := false) [hp]
  fail_if_success vampire (parallel := false) (focusedSearch := false) (directProof := false) [hp, hq]
  fail_if_success vampire (parallel := false) (focusedSearch := false) (directProofHeartbeats := 0) [hp, hq]
  exact ⟨hp, hq⟩

-- An explicit identifier can close the original goal before decomposition.
-- Wrapping the same hint bypasses that probe and still exercises the race.
example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 4 "early" vampire only [h]

example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 4 "unprepared race" vampire only [(h)]

example (p q : Prop) (h : p ∧ q) : p ∧ q := by
  index_route 4 "unprepared race" vampire (rewriteIndexLemmasPerTerm := 0) [h]

opaque P : Nat → Prop

-- A non-identifier hint bypasses the speculative probe. Both dedicated
-- workers can now query the index at P x. The caller must initialize it
-- before the race or the first such query can hang on Lean -j 1.
example (x : Nat) (h : P x ∧ P x) : P x ∧ P x := by
  index_route 4 "prepared race" vampire (focusedSearch := false) [(h)]

-- A warm imported tree must leave the local tree available for declarations
-- introduced later in this file. No attribute supplies this equation.
def f (x : Nat) := x
theorem f_eq (x : Nat) : f x = x := rfl

example (x : Nat) : f x = x := by
  run_tac withMainContext do
    let target ← (← getMainGoal).getType
    Meta.withLocalDeclD `fact target fun h => do
      let fact : VampireHammer.Lemma := ⟨⟨h, target, .leaf "test"⟩, #[]⟩
      let found := fun (lemmas : Array VampireHammer.Lemma) =>
        lemmas.any fun lemma => (lemma.proof.find? (·.isConstOf ``f_eq)).isSome
      let collect := VampireHammer.AttributeLemmas.collect #[fact]
      if found (← withOptions (vampire.rewriteIndexLemmas.set · false) collect) then
        throwError "selected a rewrite lemma with the index disabled"
      unless found (← collect) do throwError "did not index the local rewrite lemma"
  rfl

end RewriteIndexInitializationTests
