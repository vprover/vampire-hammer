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
