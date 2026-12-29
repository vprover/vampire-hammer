import VampireHammer

set_option vampire.executable "Tests/testdata/scripts/failure-diagnostics-vampire.sh"
set_option vampire.irOptions "--random_seed 18"
set_option vampire.use_portfolio false
set_option vampire.datatypes false
set_option vampire.attributeLemmas false
set_option vampire.timeLimit 2
set_option vampire.diskCache false

-- Keep strict behavior by default. In partial mode, solve the middle
-- leaf even though its predecessor failed, and preserve the sibling.
example (P Q R S : Prop) (p : P) (q : Q) (r : R) (s : S) : (P ∧ Q ∧ R) ∧ S := by
  constructor
  fail_if_success vampire only [q]
  vampire only [q] (leaveGoals := true)
  · exact p
  · exact r
  · exact s

-- A complete proof is still a success.
example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  vampire only [p, q] (leaveGoals := true)

-- Never expose the internal negated conjecture or temporary binders.
set_option vampire.leaveGoals true in
example (P Q : Prop) (h : P → Q) : P → Q := by
  vampire only [] (irOptions := "--random_seed 17") (parallel := false)
  guard_target = P → Q
  exact h

example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  vampire only [p] (leaveGoals := true) (decomposeGoals := false)
  guard_target = P ∧ Q
  exact ⟨p, q⟩

-- A failed launch and an invalid premise are errors even in partial mode.
example (P : Prop) (p : P) : P := by
  fail_if_success vampire only [unknown_vampire_hint] (leaveGoals := true)
  fail_if_success vampire only [] (leaveGoals := true) (irOptions := "--random_seed 20")
  exact p

-- Exercise an ordinary Vampire invocation without the status fixture.
set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh" in
example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  vampire only [p] (leaveGoals := true)
  guard_target = Q
  exact q

-- Both implications are real user obligations. A failed branch restores
-- its own binder, so the user can still introduce it explicitly.
example (P Q : Prop) (forward : P → Q) (backward : Q → P) : P ↔ Q := by
  vampire only [forward] (leaveGoals := true) (irOptions := "--random_seed 19")
  guard_target = Q → P
  intro q
  exact backward q

-- Return to the original goal on backtracking, with no incomplete cache hit.
example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  fail_if_success
    vampire only [p] (leaveGoals := true)
    done
  vampire only [p] (leaveGoals := true)
  exact q

-- Failed reconstruction leaves the original proposition, never a proof
-- obligation over the prover's private constants. Reject malformed output.
set_option vampire.directProof false in
example (P : Prop) (p : P) : P := by
  fail_if_success vampire only [p] (leaveGoals := true) (irOptions := "--random_seed 21")
  vampire only [p] (leaveGoals := true) (irOptions := "--random_seed 23")
  guard_target = P
  exact p

section
set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.irOptions ""

-- Even with structural decomposition off, the proof under Nonempty α
-- leaves a genuine empty-domain branch. Only the user may use hα.
set_option vampire.decomposeGoals false in
example (α : Type) (P : Prop) (h : α → P) (hα : Nonempty α) : P := by
  fail_if_success vampire only [h]
  vampire only [h] (leaveGoals := true)
  guard_target = P
  guard_hyp hEmpty : ¬ Nonempty α
  exact False.elim (hEmpty hα)

-- Nested splits must retain both obligations and the unrelated sibling.
set_option vampire.parallel false in
example (α β : Type) (P Q : Prop) (h : α → β → P) (ha : Nonempty α)
    (hb : Nonempty β) (q : Q) : P ∧ Q := by
  constructor
  vampire only [h] (leaveGoals := true)
  · exact False.elim (hEmpty ha)
  · exact False.elim (hEmpty hb)
  · exact q

-- Disabling deferred inhabitants does not create speculative splits.
example (α : Type) (P : Prop) (h : α → P) (hα : Nonempty α) : P := by
  vampire only [h] (leaveGoals := true) (deferInhabitants := false)
  fail_if_success guard_hyp hEmpty : ¬ Nonempty α
  exact h (Classical.choice hα)
end
