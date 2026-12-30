import VampireHammer
import Mathlib.Logic.Function.Basic

open Lean Meta Elab Tactic

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option vampire.attributeLemmas false

namespace AutomaticUnfoldingTests

private def relationalTransitive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y → R y z → R x z
private def both (p q : Prop) : Prop := p ∧ q
private def wrapped {α : Type} (P : α → Prop) (x : α) : Prop := P x
private def nested {α : Type} (P : α → Prop) (x : α) : Prop := wrapped P x
private def scalarPredicate (n : Nat) : Prop := n = 0
private def instanceOnly {α : Type} [DecidableEq α] (x : α) : α := x
private def explicitDecision {α : Type} (_decision : DecidableEq α) (x : α) : α := x
private def instanceAndPredicate {α : Type} [DecidableEq α]
    (P : α → Prop) (x : α) : Prop := P x

elab "check_unfold " source:term " becomes " expected:term : tactic => withMainContext do
  let expression ← Term.elabTerm source none
  let expected ← Term.elabTerm expected none
  Term.synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  let expected ← instantiateMVars expected
  let unfolded ← VampireHammer.SourceNormalization.unfoldForFirstOrder expression
  unless unfolded == expected do
    throwError "unexpected unfolding: {unfolded}; expected {expected}"

example {α : Type} (P : α → Prop) (x : α) (p q : Prop) : True := by
  check_unfold (nested P x) becomes (P x)
  check_unfold (both p q) becomes (p ∧ q)
  -- Already first-order symbols stay opaque, even when definitions exist.
  check_unfold (scalarPredicate 0) becomes (scalarPredicate 0)
  trivial

-- A function-shaped instance is a monomorphization parameter. An ordinary
-- function argument still requires unfolding when an instance precedes it.
example {α : Type} [DecidableEq α] (P : α → Prop) (x : α) : True := by
  check_unfold (instanceOnly x) becomes (instanceOnly x)
  check_unfold (explicitDecision (inferInstance : DecidableEq α) x) becomes (x)
  check_unfold (instanceAndPredicate P x) becomes (P x)
  trivial

set_option vampire.autoUnfoldLimit 0 in
example {α : Type} (P : α → Prop) (x : α) : True := by
  check_unfold (nested P x) becomes (nested P x)
  trivial

set_option vampire.autoUnfoldLimit 1 in
example {α : Type} (P : α → Prop) (x : α) : True := by
  check_unfold (nested P x) becomes (wrapped P x)
  trivial

set_option vampire.autoUnfold false in
example {α : Type} (P : α → Prop) (x : α) : True := by
  check_unfold (nested P x) becomes (nested P x)
  trivial

elab "check_constructor_reduction " source:term " becomes " expected:term : tactic =>
  withMainContext do
    let term ← Term.elabTerm source none
    let expected ← Term.elabTerm expected none
    Term.synthesizeSyntheticMVarsNoPostponing
    let reduced ← VampireHammer.UnfoldingPlan.reduceConstructors (← instantiateMVars term)
    unless reduced == (← instantiateMVars expected) do
      throwError "unexpected constructor reduction: {reduced}"

example {α β : Type} (f : α → β) (x : α) (s : Option α) : True := by
  check_constructor_reduction (Option.map f (some x), Option.map f s)
    becomes (some (f x), Option.map f s)
  trivial

set_option vampire.directProof false in
set_option vampire.cache false in
example {α β : Type} (f : α → β) (x : α) (s : Option α)
    (h : s = some x) : Option.map f s = some (f x) := by
  vampire only [h]

set_option vampire.outputPath "artifacts/automatic-unfolding/custom-relation.p" in
theorem custom_relation {α : Type} (R : α → α → Prop) (a b c : α)
    (ht : relationalTransitive R) (hab : R a b) (hbc : R b c) : R a c := by
  vampire [ht, hab, hbc]

set_option vampire.outputPath "artifacts/automatic-unfolding/prop-wrapper.p" in
theorem prop_wrapper (p q : Prop) (h : both p q) : p := by
  vampire [h]

#print axioms custom_relation
#print axioms prop_wrapper

def planRoot (n : Nat) : Prop := n = 0
def planRoot.neighbor (n : Nat) : Prop := n = 1

private class InnerCheck (α : Type) where
  check : α → Prop

private class OuterCheck (α : Type) where
  check : α → Prop

private instance : InnerCheck Nat := ⟨fun n => n = 0⟩
private instance : OuterCheck Nat := ⟨InnerCheck.check⟩

private def predicateWrapper {α : Type} (p : α → Prop) : α → Prop := p
private def predicateAlias := @predicateWrapper
private def changingWrapper {α : Type} (p : α → Prop) : α → Prop := fun x => ¬ p x
@[irreducible] private def hiddenWrapper {α : Type} (p : α → Prop) : α → Prop := p

elab "check_plan_apply " "[" names:ident,* "]" source:term " becomes " expected:term : tactic =>
  withMainContext do
    let planned ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
    let source ← Term.elabTerm source none
    let expected ← Term.elabTerm expected none
    Term.synthesizeSyntheticMVarsNoPostponing
    let actual ← VampireHammer.UnfoldingPlan.apply planned (← instantiateMVars source)
    unless actual == (← instantiateMVars expected) do
      throwError "unexpected planned unfolding: {actual}; expected {expected}"

example (n : Nat) : True := by
  check_plan_apply [planRoot] (planRoot n ∧ planRoot.neighbor n)
    becomes (n = 0 ∧ planRoot.neighbor n)
  check_plan_apply [InnerCheck.check] (OuterCheck.check n) becomes (n = 0)
  trivial

example (p : Nat → Prop) (n : Nat) : True := by
  check_plan_apply [] ((Set.ofPred p).Mem n) becomes (p n)
  check_plan_apply [] (n ∈ Set.ofPred p) becomes (p n)
  check_plan_apply [] (n ∈ Set.ofPred (fun k : Nat => ∃ j, k = j)) becomes (∃ j, n = j)
  check_plan_apply [] (n ∈ Set.ofPred (fun k : Nat => k ≤ n))
    becomes (n ∈ Set.ofPred (fun k : Nat => k ≤ n))
  check_plan_apply [] (n ∈ (Set.ofPred p ∩ Set.ofPred p)) becomes (n ∈ (Set.ofPred p ∩ Set.ofPred p))
  check_plan_apply [] (predicateWrapper p n) becomes (p n)
  check_plan_apply [] (predicateAlias p n) becomes (p n)
  check_plan_apply [] (predicateWrapper p) becomes (predicateWrapper p)
  check_plan_apply [] (Set.ofPred p) becomes (Set.ofPred p)
  check_plan_apply [] (changingWrapper p n) becomes (changingWrapper p n)
  check_plan_apply [] (hiddenWrapper p n) becomes (hiddenWrapper p n)
  trivial

end AutomaticUnfoldingTests
