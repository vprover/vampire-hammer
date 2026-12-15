import VampireHammer

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 3

-- No value of either fiber occurs in the context. The two premises need the
-- same guarded predicates under their correlated pair of binders.
example (B C : Nat → Type) (n : Nat) (k : B n → Nat) (flag : Prop)
    (p q : (x : B n) → C (k x) → Prop)
    (hp : ∀ x y, p x y) (step : ∀ x y, p x y → q x y ∧ p x y) :
    flag ∨ ¬ (∃ x, ∃ y, ¬ q x y ∨ ¬ p x y) := by
  fail_if_success vampire only [step]
  vampire only [hp, step]

-- The actual second index is `k a`. The valid-pair theorem uses both observed
-- terms as witnesses, so the guarded premises can reach the ground predicate.
example (B C : Nat → Type) (n : Nat) (k : B n → Nat)
    (p q : (x : B n) → C (k x) → Prop)
    (hp : ∀ x y, p x y) (step : ∀ x y, p x y → q x y)
    (a : B n) (b : C (k a)) : q a b := by
  vampire only [hp, step]

-- A universal premise gives no witness when every second fiber is empty.
example (k : Fin 1 → Nat) (hk : k = fun _ => 0)
    (r : (x : Fin 1) → Fin (k x) → Prop) : ¬ (∃ x y, r x y) := by
  have h : ∀ x y, r x y := by
    subst k
    exact fun _ y => Fin.elim0 y
  fail_if_success
    have impossible : ∃ x y, r x y := by vampire only [h]
  subst k
  exact fun ⟨_, y, _⟩ => Fin.elim0 y

open Lean Meta Elab VampireHammer.IR

-- Inspect the exported ground link independently of the search and replay.
run_meta Term.TermElabM.run' do
  let declaration ← Term.elabTerm (← `(∀ (B C : Nat → Type) (n : Nat)
      (k : B n → Nat) (p q : (x : B n) → C (k x) → Prop)
      (_ : ∀ x y, p x y) (_ : ∀ x y, p x y → q x y)
      (a : B n) (b : C (k a)), ¬ q a b)) none
  forallBoundedTelescope (← instantiateMVars declaration) (some 10) fun xs goal =>
    withLocalDeclD `negatedGoal goal fun proof => do
      let sources : Array Source := #[
        { name := `goal, role := .negatedConjecture, statement := goal, proof? := some proof },
        { name := `hp, statement := ← inferType xs[6]!, proof? := some xs[6]! },
        { name := `step, statement := ← inferType xs[7]!, proof? := some xs[7]! }]
      let selected := ({} : Std.HashSet Name).insert `hp |>.insert `step
      let (guarded, rawGoals) ← DependentTypingGuards.encode sources selected
      unless guarded.size == 6 do throwError "expected two guarded premises and one valid-pair witness"
      let #[raw] := rawGoals | throwError "expected exactly one raw goal copy"
      unless raw.role == .axiom && raw.statement == goal && raw.proof? == some proof do
        throwError "the raw goal copy changed the checked evidence or the expected role"
      let unrelated := sources.set! 0 { sources[0]! with
        statement := mkConst ``True
        proof? := some (mkConst ``True.intro) }
      let (untouched, added) ← DependentTypingGuards.encode unrelated selected
      unless added.isEmpty && untouched.size == unrelated.size && (untouched.zip unrelated).all
          (fun (before, after) => before.name == after.name && before.role == after.role &&
            before.statement == after.statement && before.proof? == after.proof?) do
        throwError "guard normalization changed sources without a matching goal"
      let translated ← translate (#[guarded[0]!] ++ guarded.extract 3 6)
      unless translated.rejected.isEmpty do throwError "failed to translate the guarded ground assertions"
      let translated ← translated.enrich rawGoals
      unless translated.rejected.isEmpty do throwError "failed to translate the raw checked evidence"
      let facts := translated.problem.facts
      unless (facts.filter (·.role == .negatedConjecture)).size == 1 &&
          facts.back?.any (fun fact => fact.role == .axiom && fact.statement == goal && fact.proof? == some proof) do
        throwError "translation lost the raw checked evidence or changed the unique conjecture"
      let .app (.builtin .not _) predicate := facts[0]!.body |
        throwError "expected a negated predicate over the ground pair"
      let pair := predicate.getAppFnArgs.2
      let witness := facts[1]!.body.getAppFnArgs.2
      unless pair.size == 2 && witness.size >= 2 && witness.extract (witness.size - 2) witness.size == pair do
        throwError "the negated predicate and the validity assertion use different pairs"
      let (_, output) ← renderProblem translated.problem
      unless output.facts.size == 5 do throwError "the rendered problem lost a guarded or raw assertion"
