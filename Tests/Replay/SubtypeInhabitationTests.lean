import VampireHammer
import Mathlib.Algebra.Group.Subgroup.Defs

open Lean Meta Elab Tactic VampireHammer.IR

private def fixture (type : Expr) : Problem × Output :=
  let sig : Signature := { tycons := #[{ name := "carrier", arity := 0, interp := { value := type } }] }
  ({ sig }, { dialect := .tf0, text := "", sorts := #[("carrier", 0, [])], symbols := #[], facts := #[] })

elab "expect_missing_carrier " spec:term : tactic => withMainContext do
  let type ← whnfD (← elabTerm spec none)
  let (problem, output) := fixture type
  unless (← Replay.missingSorts problem output).size == 1 do
    throwError "replay assumed a witness for {type}"

-- Replay a recorded `rectify` step that drops a vacuous binder. The final
-- proof still needs an actual value of the Lean carrier to apply the input.
elab "replay_carrier " spec:term " using " hypothesis:ident " [" hints:term,* "]" : tactic =>
    withMainContext do
  let type ← whnfD (← elabTerm spec none)
  unless type.isAppOfArity ``Subtype 2 do throwError "expected a normalized subtype"
  let terms := hints.getElems
  let target ← getMainTarget
  let inhabitants ← withLocalDeclD `negatedGoal (mkApp (mkConst ``Not) target) fun negatedGoal => do
    let collection ← VampireHammer.Premise.collect { terms } negatedGoal.fvarId!
    unless terms.isEmpty do
      unless collection.premises.size == 1 && collection.data.size == 1 do
        throwError "expected one selected structure value and the negated goal"
      unless collection.hintInhabitants.size == 1 do
        throwError "the selected structure did not contribute exactly one data field"
      let inhabitant := collection.hintInhabitants[0]!
      unless ← isDefEq inhabitant.type type do
        throwError "the selected structure did not contribute a carrier witness"
      Meta.check inhabitant.value
    return collection.inhabitants.map (·.value)
  let hypothesis ← elabTerm hypothesis none
  let (problem, output) := fixture type
  let carrier : Ty := .con 0 []
  let contradiction := Tm.builtin .false []
  let premise := Tm.app (.builtin .all [carrier]) (.lam carrier contradiction)
  let problem := { problem with facts := #[{
    name := `premise, role := .axiom, body := premise, statement := ← inferType hypothesis,
    proof? := some hypothesis }] }
  let output := { output with facts := #[("premise", 0)] }
  let proof : Proof.DecodedProof := { sig := problem.sig, symbols := #[], steps := #[
    { name := "premise", role := "axiom", formula := premise, binders := #[("X", carrier)], fact? := some 0 },
    { name := "done", role := "plain", formula := contradiction, parents := #["premise"],
      inference? := some { rule := "rectify", info := #[], parents := #[⟨"premise"⟩] } }] }
  unless terms.isEmpty do
    unless (← Replay.missingSorts problem output).size == 1 do
      throwError "replay assumed a witness for {type} without the selected value"
  unless (← Replay.missingSorts problem output inhabitants).isEmpty do
    throwError "replay could not recover a witness for {type}"
  proof.validate problem
  let witness ← instantiateMVars (← Replay.replay problem output proof (inhabitants := inhabitants))
  if witness.hasMVar || witness.hasSorry then throwError "incomplete reconstructed proof"
  Meta.check witness
  (← getMainGoal).assign witness
  replaceMainGoal []

section ReplayChecks

set_option vampire.onlyFacts true

-- Only a selected property can justify constructing the element. In the
-- first case the proof determines the value, in the second it is existential.
run_meta do
  withLocalDeclD `p (← mkArrow (mkConst ``Nat) (mkSort .zero)) fun p => do
    let type ← mkAppM ``Subtype #[p]
    let negated ← withLocalDeclD `n (mkConst ``Nat) fun n => mkLambdaFVars #[n] (mkNot (mkApp p n))
    let other ← mkAppM ``Subtype #[negated]
    for prop in #[mkApp p (mkNatLit 7), ← mkAppM ``Exists #[p]] do
      withLocalDeclD `hp prop fun hp => do
        let evidence : Replay.Inhabitants := { properties := #[hp], budget := ← IO.mkRef 64 }
        let some proof ← Replay.inhabitant? type evidence | throwError "missing subtype evidence"
        Meta.check proof
        unless ← isDefEq (← inferType proof) (← mkAppM ``Nonempty #[type]) do
          throwError "wrong subtype evidence"
        if (← Replay.inhabitant? other evidence).isSome then throwError "accepted another predicate"
        if (← Replay.inhabitant? type (some { evidence with properties := #[] })).isSome then
          throwError "used an unselected local proof"

-- A range can reach replay as a raw subtype with no instance on that
-- spelling. The source instance still supplies a genuine value.
example {α β : Type} [Nonempty α] (f : α → β)
    (h : {b : β // ∃ a, f a = b} → False) : False := by
  replay_carrier {b : β // ∃ a, f a = b} using h []

example {α β : Type} [Nonempty α] (f : α → β)
    (h : {b : β // ∃ a, b = f a} → False) : False := by
  replay_carrier {b : β // ∃ a, b = f a} using h []

set_option linter.unusedTactic false in
example {α β : Type} (_f : α → β) (_g : β → β) : True := by
  expect_missing_carrier {b : β // ∃ a, _f a = b}
  expect_missing_carrier {b : β // ∃ _ : Nat, _g b = b}
  trivial

-- Mathlib supplies `One ↥S` without needing a selected `One` dictionary.
example {G : Type u} [Group G] (S : Subgroup G) (h : ↥S → False) : False := by
  replay_carrier ↥S using h []

private structure Pocket (α : Type u) where
  contains : α → Prop
  hasPoint : ∃ a, contains a

private def PocketCarrier {α : Type u} (pocket : Pocket α) : Type u := Subtype pocket.contains

private instance {α : Type u} : CoeSort (Pocket α) (Type u) := ⟨PocketCarrier⟩

private instance {α : Type u} (pocket : Pocket α) : Nonempty (↥pocket) := by
  obtain ⟨a, contains⟩ := pocket.hasPoint
  exact ⟨⟨a, contains⟩⟩

-- The source instance is indexed by the coerced carrier. Only its reduced
-- subtype reaches replay, and the carrier has no `One` instance.
example {α : Type u} (pocket : Pocket α) (h : ↥pocket → False) : False := by
  replay_carrier ↥pocket using h []

set_option linter.unusedTactic false in
example {α : Type u} (_pocket : Pocket α) : True := by
  expect_missing_carrier {a : α // _pocket.contains a ∧ False}
  trivial

private structure Bucket (α : Type u) where
  contains : α → Prop

private def BucketCarrier {α : Type u} (bucket : Bucket α) : Type u := Subtype bucket.contains

private instance {α : Type u} : CoeSort (Bucket α) (Type u) := ⟨BucketCarrier⟩

private structure PointAt (α : Type u) where
  point : α
  valid : True

private noncomputable def selectedPoint {α : Type u} (bucket : Bucket α)
    (existsPoint : ∃ _a : ↥bucket, True) : PointAt (↥bucket) :=
  ⟨Classical.choose existsPoint, trivial⟩

-- In `only` mode, a proof omitted from the problem cannot supply a witness.
set_option linter.unusedTactic false in
example {α : Type u} (bucket : Bucket α) (_existsPoint : ∃ _a : ↥bucket, True) : True := by
  expect_missing_carrier ↥bucket
  trivial

-- Supplying a structure value explicitly makes its data field available without
-- registering an instance or assuming that other buckets have points.
example {α : Type u} (bucket : Bucket α) (existsPoint : ∃ _a : ↥bucket, True) (h : ↥bucket → False) :
    False := by
  replay_carrier ↥bucket using h [selectedPoint bucket existsPoint]

end ReplayChecks

set_option vampire.directProof false in
set_option vampire.cache false in
set_option vampire.use_portfolio false in
set_option vampire.deferInhabitants false in
example {α : Type u} (bucket : Bucket α) (existsPoint : ∃ _a : ↥bucket, True)
    (p : Prop) (h : ↥bucket → p) : p := by
  fail_if_success vampire only [h]
  vampire only [h, selectedPoint bucket existsPoint]
