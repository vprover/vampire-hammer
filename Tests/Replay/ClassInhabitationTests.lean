import VampireHammer

open Lean Meta Elab Tactic VampireHammer.IR

private def recordProblem (type : Expr) : Problem × Output :=
  let sig : Signature := { tycons := #[{ name := "record", arity := 0, interp := { value := type } }] }
  ({ sig }, { dialect := .tf0, text := "", sorts := #[("record", 0, [])], symbols := #[], facts := #[] })

elab "expect_missing_record " spec:term : tactic => withMainContext do
  let type ← elabTerm spec none
  let (problem, output) := recordProblem type
  unless (← Replay.missingSorts problem output).size == 1 do
    throwError "synthesized a dictionary without evidence for {type}"

-- Reconstruct a vacuous binder elimination with a class as the ground sort.
-- The input alone is insufficient if the dictionary could be empty.
elab "check_record_replay " hypothesis:ident : tactic => withMainContext do
  let h ← elabTerm hypothesis none
  let statement ← inferType h
  let .forallE _ type _ _ := statement | throwError "expected a quantified premise"
  let (problem, output) := recordProblem type
  let carrier : Ty := .con 0 []
  let contradiction := Tm.builtin .false []
  let premise := Tm.app (.builtin .all [carrier]) (.lam carrier contradiction)
  let problem := { problem with facts := #[{
    name := `premise, role := .axiom, body := premise, statement, proof? := some h }] }
  let output := { output with facts := #[("premise", 0)] }
  let proof : Proof.DecodedProof := { sig := problem.sig, symbols := #[], steps := #[
    { name := "premise", role := "axiom", formula := premise, binders := #[("X", carrier)], fact? := some 0 },
    { name := "done", role := "plain", formula := contradiction, parents := #["premise"],
      inference? := some { rule := "rectify", info := #[], parents := #[⟨"premise"⟩] } }] }
  unless (← Replay.missingSorts problem output).isEmpty do throwError "missing witness for {type}"
  proof.validate problem
  let witness ← instantiateMVars (← Replay.replay problem output proof)
  if witness.hasMVar || witness.hasSorry then throwError "incomplete replay"
  Meta.check witness
  (← getMainGoal).assign witness
  replaceMainGoal []

private class Point (α : Sort u) where
  point : α

private class PairOfValues (α β : Type u) where
  left : α
  right : β

private class SinglePoint (α : Sort u) extends Point α where
  eq_point : ∀ a : α, a = point

example {α : Sort u} (_x : α) (h : Point α → False) : False := by
  check_record_replay h

example {α : Sort u} (_x : α) [Subsingleton α] (h : SinglePoint α → False) : False := by
  check_record_replay h

example {α β : Type u} (_x : α) (_y : β) (h : PairOfValues α β → False) : False := by
  check_record_replay h

set_option vampire.onlyFacts true in
example {α : Type u} [Nonempty α] (h : Inhabited α → False) : False := by
  check_record_replay h

-- An unselected proof cannot justify a field in only mode.
set_option vampire.onlyFacts true in
example {α : Type u} (_x : α) [Subsingleton α] : True := by
  expect_missing_record (SinglePoint α)
  trivial

example {_α : Sort u} : True := by
  expect_missing_record (Point _α)
  trivial

example {α : Type u} (_x : α) : True := by
  expect_missing_record (SinglePoint α)
  trivial

example {α _β : Type u} (_x : α) : True := by
  expect_missing_record (PairOfValues α _β)
  trivial

-- A vacuous function binder can have an identity or projection witness
-- even when neither its domain nor its codomain is known to have elements.
private structure Parcel (α : Type u) (β : Type v) where
  left : α
  right : β

set_option vampire.onlyFacts true in
example {α : Sort u} (h : (α → α) → False) : False := by
  check_record_replay h

example {α : Type u} {β : Type v} (h : (Parcel α β → β) → False) : False := by
  check_record_replay h

example {α : Type u} {β : Type v} (h : (α → β → α) → False) : False := by
  check_record_replay h

set_option vampire.onlyFacts true in
example {_α : Type u} {_β : Type v} : True := by
  expect_missing_record (_α → _β)
  expect_missing_record (Parcel _α _α → _β)
  trivial

private structure Box (α : Type u) where
  contents : α

private structure InversePair (α : Type u) (β : Type v) where
  forward : α → β
  backward : β → α
  left : ∀ a, backward (forward a) = a
  right : ∀ b, forward (backward b) = b

set_option vampire.onlyFacts true in
example {α : Type u} {β : Type v} (_p : InversePair α β)
    (h : InversePair β α → False) : False := by
  check_record_replay h

example {α : Type u} (h : InversePair (Box α) α → False) : False := by
  check_record_replay h

example {_α : Type u} {_β : Type v} : True := by
  expect_missing_record (InversePair _α _β)
  expect_missing_record (InversePair (Parcel _α _β) _α)
  trivial

private structure ConstantMap (α : Type u) where
  f : α → α
  constant : ∀ a b, f a = f b

-- A function alone cannot certify an unrelated law.
example {_α : Type u} : True := by
  expect_missing_record (ConstantMap _α)
  trivial

set_option vampire.onlyFacts true in
example {α : Type u} {β : Type v} (_hidden : Nonempty (InversePair α β)) : True := by
  expect_missing_record (InversePair β α)
  trivial
