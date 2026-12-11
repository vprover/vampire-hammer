import VampireHammer

/-!
The `grind` unfolding mode (`vampire.unfoldMode "grind"`, the default): only `[reducible]`
definitions are unfolded, in every fact; every other definition stays folded,
and Lean's equation lemmas of the definitions the problem applies connect
the folded and unfolded forms.
-/

open Lean Meta Elab Tactic

set_option vampire.unfoldMode "grind"
set_option vampire.cache false

namespace GrindUnfoldModeTests

/-! Reducible definitions open in every fact, other definitions stay folded. -/

@[reducible] def twice (n : Nat) : Nat := n + n
def thrice (n : Nat) : Nat := n + n + n

elab "check_reducible_unfolding " e:term " becomes " expected:term : tactic => do
  let e ← Term.elabTerm e none
  let expected ← Term.elabTerm expected none
  Term.synthesizeSyntheticMVarsNoPostponing
  let unfolded ← VampireHammer.SourceNormalization.unfoldReducible (← instantiateMVars e)
  unless unfolded == (← instantiateMVars expected) do
    throwError "unexpected reducible unfolding: {unfolded}"

example (a b : Nat) : True := by
  check_reducible_unfolding (twice a = thrice b) becomes (a + a = thrice b)
  trivial

-- `≥` and `≠` are reducible; instances and type abbreviations are not opened.
example (a b : Nat) : True := by
  check_reducible_unfolding (a ≥ b ∧ a ≠ b) becomes (b ≤ a ∧ ¬ a = b)
  trivial

example (a b : Nat) (h : twice a = twice b) : a + a = b + b := by
  vampire only [h]

/-! A folded definition meets its unfolded form through its equation. -/

example (a b : Nat) (h : thrice a = thrice b) : a + a + a = b + b + b := by
  vampire [h]

/-! Definitions of propositions: the equation is exported as `↔`. -/

def relationalTransitive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y → R y z → R x z

def both (p q : Prop) : Prop := p ∧ q

theorem custom_relation {α : Type} (R : α → α → Prop) (a b c : α)
    (ht : relationalTransitive R) (hab : R a b) (hbc : R b c) : R a c := by
  vampire [ht, hab, hbc]

theorem prop_wrapper (p q : Prop) (h : both p q) : p := by
  vampire [h]

/-- The goal opens to binders (goal preparation); the hypotheses stay folded. -/
theorem compose_transitive {α : Type} (R S : α → α → Prop)
    (hR : relationalTransitive R) (hS : relationalTransitive S) :
    relationalTransitive (fun x y => R x y ∧ S x y) := by
  vampire [hR, hS]

#print axioms custom_relation
#print axioms prop_wrapper
#print axioms compose_transitive

end GrindUnfoldModeTests
