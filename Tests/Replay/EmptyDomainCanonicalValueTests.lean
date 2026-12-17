import VampireHammer.EmptyDomains
import Mathlib.Data.Set.Image

open Lean Meta Elab Tactic

elab "close_empty " domain:term " using " hypothesis:ident : tactic => withMainContext do
  let type ← elabTerm domain none
  let proof ← elabTerm hypothesis none
  let some id := proof.fvarId? | throwError "expected a local emptiness hypothesis"
  let remaining ← VampireHammer.EmptyDomains.closeEmpty (← getMainGoal) type id
  replaceMainGoal remaining.toList

-- Preserve the ordinary simplification of set operations after the preimage
-- is rewritten to the designated empty set.
example {α β γ : Type} (f : α → β) (g : α → γ) (s : Set β) (h : ¬ Nonempty α) :
    g '' (f ⁻¹' s) = ∅ := by
  close_empty α using h

private def Reading (α : Type u) := α → Nat

private instance {α : Type u} : EmptyCollection (Reading α) :=
  ⟨fun _ => 42⟩

private noncomputable def isEmptyReading {α : Type u} (f : Reading α) : Bool :=
  @decide (f = ∅) (Classical.propDecidable _)

@[simp] private theorem isEmptyReading_empty {α : Type u} :
    isEmptyReading (∅ : Reading α) = true := by
  simp [isEmptyReading]

-- A different function-valued type can have its own `∅`, here a function
-- returning a natural number rather than a predicate.
example {α : Type u} (f : Reading α) (h : ¬ Nonempty α) : isEmptyReading f = true := by
  close_empty α using h

-- Ordinary functions still use the empty-domain eliminator.
example {α β : Type} (f : α → β) (g : β → α) (h : ¬ Nonempty α) : g ∘ f = id := by
  close_empty α using h

-- No inhabitant of the outer index is needed to eliminate the inner one.
example {α β γ : Type*} (f g : α → β → γ) (h : ¬ Nonempty β) : f = g := by
  close_empty β using h

private def Table (α β γ : Type*) := α → β → γ

-- Keep the named carrier when simp compares the two canonical values.
example {α β γ : Type*} (f g : Table α β γ) (hne : f ≠ g) (h : ¬ Nonempty β) : False := by
  close_empty β using h

-- An empty type elsewhere in the context does not justify replacing a
-- function on an inhabited domain by its type's designated empty value.
example {α : Type} (_h : ¬ Nonempty α) : (fun _ : Bool => 0) ≠ (∅ : Reading Bool) := by
  fail_if_success
    have : (fun _ : Bool => 0) = (∅ : Reading Bool) := by
      close_empty α using _h
  intro eq
  exact Nat.noConfusion (congrFun eq false)
