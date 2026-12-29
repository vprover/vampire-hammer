import VampireHammer.IR

/-! The IR export path solved by the real Vampire, without lean-auto. These
tests check the prover's verdict only; replay from the IR is not wired up. -/

set_option linter.unusedVariables false

/-- info: vampire: tf0, SZS status Unsatisfiable -/
#guard_msgs (info, drop warning) in
example {α : Type} (p q : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : p a) : q a := by
  vampire_status [h₁, h₂]
  sorry

theorem ir_vampire_append_nil {α : Type u} (xs : List α) : xs ++ [] = xs := List.append_nil xs

-- A polymorphic library lemma is used at `Nat` without monomorphization.
-- (With `irInstances` and `irInstanceMode "monomorphize"`, its `++` instance makes it
-- monomorphized: TF0.)
/-- info: vampire: tf1, SZS status Unsatisfiable -/
#guard_msgs (info, drop warning) in
set_option vampire.irInstances false in
example (ys : List Nat) : ys ++ [] = ys := by
  vampire_status [ir_vampire_append_nil]
  sorry

/-- info: vampire: th0, SZS status Unsatisfiable -/
#guard_msgs (info, drop warning) in
example (f : Nat → Nat) (h : ∀ g : Nat → Nat, g = fun x => g x) : f = fun y => f y := by
  vampire_status [h]
  sorry

-- Polymorphic export (`irInstanceMode "equations"`) keeps `ite` polymorphic: TF1.
/-- info: vampire: tf1, SZS status Unsatisfiable -/
#guard_msgs (info, drop warning) in
example (c : Prop) [Decidable c] (a b : Nat) (h : c) : (if c then a else b) = a := by
  vampire_status [*]
  sorry

-- The premise enrichment supplies `Nat`'s laws, so this needs no explicit premise.
-- The rewrite index would add `List.length_add_eq_lengthTRAux`, whose
-- `lengthTRAux` equation needs a higher-order dialect.
/-- info: vampire: tf0, SZS status Unsatisfiable -/
#guard_msgs (info, drop warning) in
set_option vampire.rewriteIndexLemmas false in
example (xs : List Nat) : xs.length + 0 = xs.length := by
  vampire_status
  sorry

-- An unprovable goal: the problem is satisfiable.
/-- info: vampire: tf0, SZS status Satisfiable -/
#guard_msgs (info, drop warning) in
example (p : Prop) : p := by
  vampire_status
  sorry

/-! Decoding and validating Vampire's proofs in every dialect. -/

/-- info: vampire: tf0, SZS status Unsatisfiable, 5 steps, 0 prover symbols -/
#guard_msgs (info, drop warning) in
example {α : Type} (p q : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : p a) : q a := by
  vampire_decode [h₁, h₂]
  sorry

theorem ir_vampire_cons_of_ne_nil {α : Type u} (xs : List α) (h : xs ≠ []) :
    ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => exact ⟨y, ys, rfl⟩

-- Polymorphic Skolem functions. Without instances, so the lemma stays
-- polymorphic.
/-- info: vampire: tf1, SZS status Unsatisfiable, 11 steps, 8 prover symbols -/
#guard_msgs (info, drop warning) in
set_option vampire.irInstances false in
example (zs : List Nat) (h : zs ≠ []) : ∃ y ys, zs = y :: ys := by
  vampire_decode [ir_vampire_cons_of_ne_nil, h]
  sorry

-- The goal is prepared (eta-normalized) before export, hence the short proof.
/-- info: vampire: th0, SZS status Unsatisfiable, 4 steps, 3 prover symbols -/
#guard_msgs (info, drop warning) in
example (f : Nat → Nat) (h : ∀ g : Nat → Nat, g = fun x => g x) : f = fun y => f y := by
  vampire_decode [h]
  sorry

-- Mapping twice over an unknown tail needs map fusion. This keeps the
-- polymorphic higher-order premise necessary even after goal conversion.
theorem ir_vampire_map_map_cons {α β γ : Type u} (f : α → β) (g : β → γ)
    (x : α) (xs : List α) :
    ((x :: xs).map f).map g = g (f x) :: xs.map (g ∘ f) := by
  simp only [List.map_cons, List.map_map]

/-- info: vampire: th1, SZS status Unsatisfiable, 16 steps, 12 prover symbols -/
#guard_msgs (info, drop warning) in
set_option vampire.irInstances false in
example (zs : List Nat) (f g : Nat → Nat) :
    ((0 :: zs).map f).map g = g (f 0) :: zs.map (g ∘ f) := by
  vampire_decode [ir_vampire_map_map_cons]
  sorry
