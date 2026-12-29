import VampireHammer.Backend_Skolemization

open Lean Meta Elab Tactic VampireHammer.BackendSkolemization

-- Require the structural path itself, without prenex conversion or grind.
elab "epsilon_replay " parent:ident " naming " "[" names:str,* "]" : tactic =>
  withMainContext do
    let h ← getFVarFromUserName parent.getId
    let names := names.getElems.map (·.getString)
    let some r ← epsilonSkolemize h names | throwError "epsilon replay failed"
    unless r.variables == names && r.values.size == names.size do throwError "wrong witness count"
    for value in r.values do
      check value
      if value.containsFVar h.fvarId! then throwError "witness depends on parent proof"
    closeMainGoal `epsilon_replay r.proof

example (α β : Type) [Nonempty β] (P : α → β → Prop) (q : Prop)
    (h : ∀ x, (∃ y, P x y) ∨ q) :
    ∀ x, P x (Classical.epsilon (P x)) ∨ q := by
  epsilon_replay h naming ["X1"]

example (P : Nat → Nat → Prop) (Q : Nat → Prop)
    (h : (∃ x y, P x y) ∧ (∃ z, Q z)) :
    (let x := Classical.epsilon fun x => ∃ y, P x y
     P x (Classical.epsilon (P x))) ∧ Q (Classical.epsilon Q) := by
  fail_if_success epsilon_replay h naming ["X1", "X2"]
  epsilon_replay h naming ["X8", "X3", "X1"]

-- A quantifier inside an opaque predicate argument is not a Skolem binder.
example (R : Prop → Nat → Prop) (P : Nat → Prop)
    (h : ∃ x, R (∃ z, P z) x) :
    R (∃ z, P z) (Classical.epsilon (R (∃ z, P z))) := by
  epsilon_replay h naming ["X0"]

-- A disjunctive parent cannot justify choosing a value from an empty sort.
example (q : Prop) (h : (∃ _ : Empty, True) ∨ q) : q := by
  fail_if_success epsilon_replay h naming ["X0"]
  exact h.elim (fun ⟨x, _⟩ => nomatch x) id

example (α : Type) (R : α → α → Prop) (h : ∀ x, ∃ y, R x y) :
    ∀ x, R x (@Classical.epsilon α ⟨x⟩ (R x)) := by
  epsilon_replay h naming ["X1"]

-- A standalone existential can supply a witness even if its domain has
-- no independently available default. The fallback must still work.
example (α : Type) (P : α → Prop) (_h : ∃ x, P x) : Nonempty α := by
  run_tac
    let h ← getFVarFromUserName `_h
    if (← epsilonSkolemize h #["X"]).isSome then throwError "assumed a default"
    let some r ← skolemize h #["X"] | throwError "lost prenex fallback"
    closeMainGoal `useWitness (← mkAppM ``Nonempty.intro #[r.values[0]!])
