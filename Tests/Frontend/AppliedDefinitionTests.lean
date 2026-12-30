import VampireHammer
import VampireHammer.Export.DefinitionAlignment
import VampireHammer.Export.BridgeLemmas

open Lean Meta VampireHammer

namespace AppliedDefinitionTests

universe u v

def Preserves {α : Type u} {β : Type v} (R : α → α → Prop) (S : β → β → Prop) (f : α → β) :=
  ∀ ⦃x y⦄, R x y → S (f x) (f y)

def Either (P Q : Prop) := P ∨ Q
def itself {α : Type u} (x : α) := x

theorem preserves_itself {α : Type u} (R : α → α → Prop) : Preserves R R itself :=
  fun _ _ h => h

theorem folded_disjunction (P Q : Prop) (h : P) : Either P Q := Or.inl h

theorem generic_rule {α β : Type u} (R : α → α → Prop) (S : β → β → Prop)
    (f : α → β) (h : Preserves R S f) : Preserves R S f := h

private def lemmaOf (name : Name) : MetaM Lemma := do
  let info ← getConstInfo name
  let proof := mkConst name (info.levelParams.map Level.param)
  return ⟨⟨proof, info.type, .leaf s!"❰{name}❱"⟩, info.levelParams.toArray⟩

private def iterateStep : Nat → Nat
  | 0 => 0
  | n + 1 => iterateStep n + 1

private def branchValue (n : Nat) := n + 1
private def wrapped (n : Nat) := if n = 0 then branchValue n else branchValue (n + 1)
private theorem choiceRule (n : Nat) : wrapped n = 0 ∨ True := Or.inr trivial
private theorem branchRule (n : Nat) : branchValue n ≠ 0 := Nat.succ_ne_zero _
private theorem keepWrapper (n : Nat) : wrapped n = wrapped n := rfl

run_meta do
  let recursive := mkApp (mkConst ``iterateStep) (mkNatLit 2)
  unless (← UnfoldingPlan.recursiveGoalHead? (← mkEq recursive (mkNatLit 2))) == some ``iterateStep do
    throwError "recursive equations were not realized"
  let target := mkConst ``False
  let choice ← lemmaOf ``choiceRule
  let branch ← lemmaOf ``branchRule
  unless (← UnfoldingPlan.linkedWrapper? target #[choice, branch]) == some ``wrapped do
    throwError "missed a conditional linking two selected rules"
  for hints in #[#[choice], #[choice, branch, ← lemmaOf ``keepWrapper]] do
    if (← UnfoldingPlan.linkedWrapper? target hints).isSome then
      throwError "unfolded an unlinked or shared definition"

private def localProperty : Prop := ∀ n : Nat, n = n

run_meta do
  let type := mkConst ``localProperty
  withLocalDeclD `h type fun h => do
    let lemma : Lemma := ⟨⟨h, type, .leaf "lctxLem h"⟩, #[]⟩
    let rules ← UnfoldingPlan.applicationRules #[lemma]
    unless rules.size == 1 && rules[0]!.type.isForall do
      throwError "did not expose the quantified local hypothesis"
    check rules[0]!.proof
    unless ← isDefEq (← inferType rules[0]!.proof) rules[0]!.type do
      throwError "invalid expansion"

run_meta do
  let lemma ← lemmaOf ``preserves_itself
  let entries ← Export.DefinitionAlignment.applicationRules #[lemma, lemma, ← lemmaOf ``folded_disjunction]
  unless entries.size == 1 do throwError "expected one distinct implication"
  let rule := entries[0]!
  unless rule.params == lemma.params && rule.type.getForallArity == 5 do
    throwError "lost a parameter or failed to expose the implication: {rule.type}"
  check rule.proof
  unless ← isDefEq (← inferType rule.proof) rule.type do throwError "wrong proof"
  unless (← Export.DefinitionAlignment.applicationRules #[lemma] 0).isEmpty do
    throwError "ignored rule limit"
  unless (← Export.DefinitionAlignment.applicationRules #[lemma, rule]).isEmpty do
    throwError "duplicated an available rule"
  unless (← Export.DefinitionAlignment.applicationRules #[← lemmaOf ``generic_rule]).isEmpty do
    throwError "expanded a property of arbitrary operations"

-- A comparison can itself hide a universal binder. Keep the comparison
-- only for the particular operator in a matching selected rule.
structure Family (ι : Type) where
  holds : ι → Prop

instance {ι : Type} : LE (Family ι) := ⟨fun f g => ∀ i, f.holds i → g.holds i⟩

def shift {ι : Type} (f : Family ι) := f
def other {ι : Type} (f : Family ι) := f
def Shifted {ι : Type} (f g : Family ι) := shift f ≤ shift g

theorem shift_mono {ι : Type} : Preserves (α := Family ι) (· ≤ ·) (· ≤ ·) shift :=
  fun _ _ h => h

theorem family_refl {ι : Type} (f : Family ι) : f ≤ f := fun _ h => h

run_meta do
  let rule ← lemmaOf ``shift_mono
  let refl ← lemmaOf ``family_refl
  let p ← UnfoldingPlan.forGoal #[rule, refl]
  let domain := mkApp (mkConst ``Family) (mkConst ``Empty)
  withLocalDeclD `a domain fun a => withLocalDeclD `b domain fun b => do
    let comparison (op : Name) : MetaM Expr := do
      mkAppM ``LE.le #[← mkAppM op #[a], ← mkAppM op #[b]]
    let target ← comparison ``shift
    let some kept ← p.stopAt? target | throwError "missed the rule's conclusion"
    let alias ← mkFreshExprMVar (← mkAppM ``Shifted #[a, b])
    let (xs, subgoal, afterAlias) ← GoalPreparation.introduceFirstOrderGoal alias.mvarId! p
    unless xs.isEmpty && afterAlias.opened == #[``Shifted] && (← subgoal.getType) == target do
      throwError "unfolded past a matching predicate behind an alias"
    if (← kept.stopAt? (← comparison ``other)).isSome ||
        (← (← UnfoldingPlan.forGoal #[refl]).stopAt? target).isSome then
      throwError "preserved an unrelated comparison"
    if (← (← UnfoldingPlan.forGoal #[rule] #[``LE.le]).stopAt? target).isSome then
      throwError "overrode the explicit unfolding request"
    let disabled ← withOptions (vampire.irAlignDefinitions.set · false) <|
      UnfoldingPlan.forGoal #[rule]
    unless disabled.applications.isEmpty do throwError "ignored disabled alignment"
    let (stripped, facts) ← kept.sources #[] (mkNot target) true
    unless facts.isEmpty && stripped.comparison?.isNone do
      throwError "used a statement template without its selected proof"
    -- Without a matching rule the hidden element of the empty index type
    -- must still be introduced into the local context.
    let g ← mkFreshExprMVar (← comparison ``other)
    let (xs, _, exposed) ← GoalPreparation.introduceFirstOrderGoal g.mvarId! p
    unless xs.size == 2 && exposed.opened.contains ``LE.le do
      throwError "failed to introduce the binder and premise of the unrelated comparison"

inductive Seen (n : Nat) : Prop where
  | intro

def Everywhere := ∀ i, Seen i

inductive Covered (n : Nat) : Prop where
  | intro : Seen n → Covered n

run_meta do
  withLocalDeclD `i (mkConst ``Nat) fun i =>
  withLocalDeclD `h (mkConst ``Everywhere) fun h => do
    let rule : Premise.Premise := {
      proof := mkConst ``Covered.intro
      statement := (← getConstInfo ``Covered.intro).type
      origin := .hint "Covered.intro" }
    let localFact : Premise.Premise := {
      proof := h, statement := mkConst ``Everywhere, origin := .hypothesis `h }
    let goal := mkApp (mkConst ``Covered) i
    let conclusions ← Export.BridgeLemmas.collect #[rule, localFact] goal none false
    let some fact ← conclusions.findM? (fun fact => isDefEq fact.statement goal)
      | throwError "missing specialization of the selected pointwise hypothesis"
    check fact.proof
    unless fact.proof.containsFVar h.fvarId! && fact.proof.containsFVar i.fvarId! do
      throwError "specialization does not use the pointwise hypothesis at the goal index"
    let absent ← Export.BridgeLemmas.collect #[rule] goal none false
    if ← absent.anyM (fun fact => isDefEq fact.statement goal) then
      throwError "specialized an omitted local hypothesis"

inductive Reports (f : Nat → Nat) (i : Nat) : Prop where
  | intro

def outer (i : Nat) := Nat.succ (Nat.succ i)

theorem reported (i : Nat) : Reports outer i := .intro

theorem chain (f g : Nat → Nat) (i : Nat) (_ : Reports f (g i)) (_ : Reports g i) :
    Reports (f ∘ g) i := .intro

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `g (← mkArrow nat nat) fun g =>
  withLocalDeclD `i nat fun i => do
    let atIndex := mkApp2 (mkConst ``Reports) g i
    withLocalDeclD `h atIndex fun h => do
      let fn := mkLambda `x .default nat (mkApp (mkConst ``outer) (mkApp g (mkBVar 0)))
      let goal := mkApp2 (mkConst ``Reports) fn i
      let rules ← #[``chain, ``reported].mapM fun name => do
        let info ← getConstInfo name
        return ({ proof := mkConst name, statement := info.type, origin := .hint name.toString } :
          Premise.Premise)
      let selected := rules.push { proof := h, statement := atIndex, origin := .hypothesis `h }
      let facts ← Export.BridgeLemmas.collect selected goal none false
      let some result ← facts.findM? (fun fact => isDefEq fact.statement goal)
        | throwError "lost the outer function when matching the composition"
      check result.proof
      unless result.proof.containsFVar h.fvarId! && (result.proof.find? (·.isConstOf ``reported)).isSome do
        throwError "did not use both selected premises at the intended arguments"

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.portfolioCores 1

-- Fixed-premise planning applies to the selected statements even without
-- ground alignment. No unselected local proposition may enter the export.
def Together (p q : Prop) := p ∧ q

set_option vampire.directProof false in
set_option vampire.unfoldMode "plan" in
set_option vampire.irAlignDefinitions false in
example (p q : Prop) (h : Together p q) : p := by
  fail_if_success vampire only []
  vampire only [h]

structure AllCovered : Prop where
  atIndex : ∀ i, Covered i

-- A single-core attempt can discharge the field before launching the prover.
set_option vampire.executable "missing-field-test-prover" in
example (h : Everywhere) : AllCovered := by
  fail_if_success vampire only [Covered.intro]
  vampire only [h, Covered.intro]

-- The conclusion of the only supplied theorem is a predicate under
-- quantifiers. It has no ground occurrence in the goal or hypothesis.
structure Endo (α : Type) where
  act : α → α
  stable : ∀ R, Preserves R R act

example {α : Type} (f : Endo α) (R : α → α → Prop) (x y : α) (h : R x y) :
    R (f.act x) (f.act y) := by
  vampire only [h, Endo.stable]

def nowhere {α : Type} (_x : α) : Prop := False

example {α : Type} (x : α) (h : nowhere x) (P : Prop) : P := by
  vampire only [h]

end AppliedDefinitionTests
