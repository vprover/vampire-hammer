import VampireHammer

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.datatypes false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 1

-- The existential quantifies over types, so Vampire cannot see the
-- conjunction. Its witness-independent conjunct still proves the claim.
example (p q : Prop)
    (h : ∃ α : Type, p ∧ ∃ x : α, x = x) (next : p → q) : q := by
  fail_if_success vampire only [next]
  vampire only [h, next]

-- Keep the universally quantified data parameter when projecting a clause
-- from an existential over a family of types.
example (p q r : Nat → Prop)
    (h : ∀ n, r n → ∃ F : Type → Type, (∃ x : F Nat, x = x) ∧ p n)
    (next : ∀ n, p n → q n) (hr : r 3) : q 3 := by
  fail_if_success vampire only [h, next]
  vampire only [h, next, hr]

-- The taken witness need not be Nat. A disjunction may also satisfy its
-- other branch, so neither hypothesis justifies the proposed conclusion.
example (p : Type → Prop) (q : Prop) (_witness : ∃ α : Type, p α ∧ Nonempty α)
    (_disj : (∃ α : Type, q ∧ Nonempty α) ∨ True) (_next : p Nat → q) : True := by
  fail_if_success
    have : q := by vampire only [_witness, _disj, _next]
  trivial

-- An ordinary term existential already exposes its conjuncts to Vampire.
example (p q : Prop) (r : Nat → Prop)
    (h : ∃ n, r n ∧ p) (next : p → q) : q := by
  vampire only [h, next]
