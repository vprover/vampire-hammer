import VampireHammer.IR

/-! The `vampire` tactic end to end: export through the IR, Vampire, decoding
and replay with the shared inference handlers, without lean-auto in the
search-and-reconstruction path. Every example is a theorem, so the kernel checks
the reconstructed proof. -/

set_option linter.unusedVariables false
-- These tests exercise search and replay: no goal is closed without Vampire.
set_option vampire.directProof false
-- They check particular proofs and renderings; the datatype pass
-- (`DatatypeInductionTests`) would race them with proofs of its own.
set_option vampire.datatypes false

theorem t1 {α : Type} (p q : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : p a) : q a := by
  vampire [h₁, h₂]

theorem ir_append_nil' {α : Type u} (xs : List α) : xs ++ [] = xs := List.append_nil xs

theorem t2 (ys : List Nat) : ys ++ [] = ys := by
  vampire [ir_append_nil']

theorem t3 {α : Type} (p : α → Prop) (r : α → α → Prop) (h : ∀ x, ∃ y, r x y) (h' : ∀ x y, r x y → p y) (a : α) : ∃ z, p z := by
  vampire [*]

theorem ir_cons_of_ne_nil {α : Type u} (xs : List α) (h : xs ≠ []) : ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => exact ⟨y, ys, rfl⟩

theorem t4 (zs : List Nat) (h : zs ≠ []) : ∃ y ys, zs = y :: ys := by
  vampire [ir_cons_of_ne_nil, h]

theorem t5 (f : Nat → Nat) (h : ∀ g : Nat → Nat, g = fun x => g x) : f = fun y => f y := by
  vampire [h]

theorem ir_map_cons {α β : Type u} (f : α → β) (x : α) (xs : List α) :
    (x :: xs).map f = f x :: xs.map f := rfl
theorem t6 (zs : List Nat) (g : Nat → Nat) : (0 :: zs).map g = g 0 :: zs.map g := by
  vampire [ir_map_cons]

-- Equational chain (superposition / demodulation).
theorem e1 {G : Type} (mul : G → G → G) (e : G) (inv : G → G)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left_id : ∀ a, mul e a = a) (left_inv : ∀ a, mul (inv a) a = e) (x y : G)
    (h : mul x y = mul x e) : y = e := by
  vampire [*]

-- Several Skolem functions and resolution.
theorem e2 {α : Type} (p q : α → Prop) (h₁ : ∀ x, p x ∨ q x) (h₂ : ∀ x, ¬ p x) (a : α) : ∃ y, q y := by
  vampire [*]

-- Polymorphic lemmas used at two different types.
theorem ir_rev_rev {α : Type u} (xs : List α) : xs.reverse.reverse = xs := List.reverse_reverse xs
theorem e3 (xs : List Nat) (ys : List Bool) : xs.reverse.reverse = xs ∧ ys.reverse.reverse = ys := by
  vampire [ir_rev_rev]

-- A polymorphic existential whose witness type is a type variable.
theorem ir_exists_mem {α : Type u} (xs : List α) (h : xs ≠ []) : ∃ x, x ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => exact ⟨y, List.mem_cons_self⟩
theorem e5 (zs : List Nat) (h : zs ≠ []) : ∃ x, x ∈ zs := by
  vampire [ir_exists_mem, h]

/-- info: 't4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t4

-- No premise is needed: the premise enrichment supplies `Nat`'s laws.
theorem e4 (xs : List Nat) : xs.length + 0 = xs.length := by
  vampire

-- An unprovable goal: Vampire finds no refutation.
/-- The Lean statement may fail under its hypotheses, or the export may be too weak. -/
#guard_msgs (substring := true) in
theorem e6 (p : Prop) : p := by
  vampire

/-! ## Proof-introduced definitions

Each of these proofs binds a symbol that Vampire introduced to the formula it
names. These tests check proof shapes, so they run a single deterministic
strategy instead of the portfolio, whose winning worker depends on timing. The check after each theorem makes sure that the symbol is still a `let`
in the proof term, so the test would notice if Vampire stopped naming. -/

open Lean in
/-- Whether the proof of `theorem` binds a `let` named `name`. -/
private def bindsLet (theorem_ name : Name) : CoreM Bool := do
  let some value := (← getConstInfo theorem_).value? (allowOpaque := true) | return false
  return (value.find? fun | .letE n .. => n == name | _ => false).isSome

-- Formula naming (`predicate_definition_introduction`, `definition_folding`).
set_option vampire.irNaming 2 in
set_option vampire.use_portfolio false in
theorem n1 {S : Type} (p q r : S → Prop) (a : S)
    (h : ∀ x, (p x ∧ q x) ∨ (r x ∧ p x) ∨ (q x ∧ r x) ∨ (p x ∧ ¬ q x))
    (g : ¬ (p a ∨ q a ∨ r a)) : False := by
  vampire [*]

set_option vampire.irNaming 2 in
set_option vampire.use_portfolio false in
theorem n2 {S : Type} (p q r : S → Prop)
    (h : ∀ x, ((p x ∧ q x) ∨ (¬ p x ∧ ¬ q x)) ↔ ((q x ∧ r x) ∨ (¬ q x ∧ ¬ r x)))
    (a : S) (hp : p a) (hq : ¬ q a) : r a := by
  vampire [*]

-- A named formula over a type variable: `sP0 : ∀ X0 : NonemptyType, …`.
theorem ir_append_cases {α : Type u} (xs ys : List α) :
    (xs ++ ys = [] ∧ xs = [] ∧ ys = []) ∨ (xs ++ ys ≠ [] ∧ (xs ≠ [] ∨ ys ≠ [])) := by
  cases xs <;> cases ys <;> simp

set_option vampire.irNaming 2 in
set_option vampire.use_portfolio false in
theorem n3 (zs ws : List Nat) (h : zs ++ ws = []) : zs = [] := by
  vampire [ir_append_cases, h]

-- Equality proxies.
set_option vampire.irOptions "--equality_proxy RSTC" in
set_option vampire.use_portfolio false in
theorem n4 {S : Type} (f : S → S) (a b : S) (h₁ : f a = b) (h₂ : ∀ x, f x = x) : a = b := by
  vampire [*]

-- Inequality splitting names `· ≠ t`; Vampire also echoes `¬ ¬ φ` as `φ`.
set_option vampire.irOptions "--inequality_splitting 1" in
set_option vampire.use_portfolio false in
theorem n5 {S : Type} (f : S → S) (a b c : S) (h₁ : a ≠ b) (h₂ : ∀ x, f x = a) : f c ≠ b := by
  vampire [*]

run_meta do
  for (theorem_, symbol) in [(``n1, `sP0), (``n2, `sP0), (``n3, `sP0),
      (``n4, `sQ0_eqProxy), (``n5, `sP0)] do
    unless ← bindsLet theorem_ symbol do
      throwError "{theorem_} does not bind the definition {symbol}"

/-! ## AVATAR

Splitting on the disjunction of two quantified formulas: the split atoms are
bound to their components, the component, split and contradiction clauses are
replayed, and the SAT refutation is checked against its trail. -/

set_option vampire.use_portfolio false in
theorem a1 {S : Type} (p q : S → Prop) (r : Prop) (a b : S)
    (h : (∀ x, p x) ∨ (∀ y, q y)) (h₁ : ¬ p a ∨ r) (h₂ : ¬ q b ∨ r) : r := by
  vampire [*]

run_meta do
  unless ← bindsLet ``a1 `spl0_1 do
    throwError "a1 does not bind the AVATAR atom spl0_1"


/-! ## FOOL

Propositions as data in first-order problems: conditionals become `$ite`
(Vampire's `fool_ite_definition`, replayed with lean-auto's `ite'` and
transported from the source's `ite` at the fact boundary), formulas as
arguments (`fool_formula_definition`), and quantification over `Prop`. -/

theorem fool1 {S : Type} (g : S → S) (p : S → Prop) [DecidablePred p] (a b : S)
    (h : ∀ y, g (if p y then a else b) = b) (hp : p a) : g a = b := by
  vampire [*]

theorem fool2 {S : Type} (f : Prop → S) (g : S → S) (p : S → Prop) (a : S)
    (h₁ : ∀ x : Prop, g (f x) = f (¬ x)) (h₄ : f (p a ∧ p a) = a) : g a = f (¬ (p a ∧ p a)) := by
  vampire [*]

theorem fool3 {S : Type} (f : Prop → S) (h : ∀ x : Prop, f x = f True) : f False = f True := by
  vampire [*]

/-! ## Conditionals in THF

Vampire's THF has no `$ite`: higher-order problems get conditionals as an
axiomatized constant instead (`Problem.withIteAxioms`). -/

theorem ite1 (f : Nat → Nat) (hf : f = fun x => if x = 0 then 1 else x) : f 0 = 1 := by
  vampire [hf]

theorem ite2 (g : Nat → Nat) (h : (fun x : Nat => if x = 0 then 1 else x) = g) : g 0 = 1 := by
  vampire [h]

-- TH1: one polymorphic `ite` with schematic axioms.
theorem ir_apply_ite {α : Type u} (f : α → α) (c : Prop) [Decidable c] (a b : α) (h : c) :
    f (if c then a else b) = f a := by simp [h]

theorem ite3 (g : Nat → Nat) (c : Prop) [Decidable c] (h : c) : g (if c then 3 else 4) = g 3 := by
  vampire [ir_apply_ite, h]

/-! ## Domain evidence

A refutation of `∀ x, P x` and `∀ x, ¬ P x` needs an element of the domain.
Without a `Nonempty` instance, replay finds one in the local context, as the
lean-auto route does: an existential hypothesis, a local function applied to a
local value, or a field of a local structure. -/

theorem dom1 {α : Type} (P : α → Prop) (exists_value : ∃ _ : α, True)
    (positive : ∀ x, P x) (negative : ∀ x, ¬P x) : False := by
  vampire [positive, negative]

theorem dom2 {α β γ : Type} (a : α) (f : α → β) (g : β → γ) (P : γ → Prop)
    (positive : ∀ x, P x) (negative : ∀ x, ¬P x) : False := by
  vampire [positive, negative]

structure IRDomainData (α β : Type) where
  point : α
  transport : α → β

theorem dom3 {α β : Type} (data : IRDomainData α β) (P : β → Prop)
    (positive : ∀ x, P x) (negative : ∀ x, ¬P x) : False := by
  vampire [positive, negative]

-- A sort in another universe, nonempty by a local instance.
theorem dom4 (G : Type u) [Nonempty G] (P : G → Prop)
    (positive : ∀ x, P x) (negative : ∀ x, ¬P x) : False := by
  vampire [positive, negative]

/-! ## Decoding Vampire's echoes

Vampire leaves the predicate naming a propositional conditional undeclared
(`iG0` of `fool_ite_definition`); its type is inferred from the definition.
In THF, Vampire commutes `∨`/`∧` when echoing an input formula; the input
check accepts the reordering and replay proves it from the fact. -/

theorem echo1 (P Q R : Prop) [Decidable P] (negative : ¬ P) (value : R) :
    if P then Q else R := by
  vampire [negative, value]

theorem echo2 {α β : Type} (P : (α → β) → Prop) (Q : Prop) (h : ∀ f, P f) :
    (∀ f, P f) ∨ Q := by
  vampire [h]

theorem echo3 {α β : Type} (P Q : (α → β) → Prop) (R : Prop)
    (existing : (∃ f, P f) ∧ R) (step : ∀ f, P f → Q f) : ∃ f, Q f := by
  vampire [existing, step]

/-! ## Goal preparation, decomposition and deferred inhabitants

The goal's binders are introduced first (`goal1`). A goal that fails as a
whole is split into its constructor fields (`split1`) or by an `@[ext]` lemma
(`split2`). A refutation that needs an element of a type without inhabitant
evidence assumes one and discharges the empty case separately (`defer1`). -/

structure IRDomain where
  carrier : Type
  predicate : carrier → Prop

def IRUniversal (domain : IRDomain) : Prop := ∀ x, domain.predicate x
def IRUniversalAlias (domain : IRDomain) : Prop := IRUniversal domain

theorem defer1 (domain : IRDomain) (q : Prop) (h : IRUniversal domain) (hq : q) :
    IRUniversalAlias domain ∧ q := by
  vampire [h, hq]

structure IRLaws (P Q : Prop) : Prop where
  first : P
  second : Q

theorem split1 (P Q : Prop) (p : P) (q : Q) : IRLaws P Q := by
  vampire [p, q]

structure IRPair where
  first : Nat
  second : Nat

@[ext] theorem IRPair.ext' (x y : IRPair) (first : x.first = y.first)
    (second : x.second = y.second) : x = y := by
  cases x; cases y; cases first; cases second; rfl

theorem split2 (x y : IRPair) (first : x.first = y.first) (second : x.second = y.second) :
    x = y := by
  vampire [first, second]

theorem goal1 : ∀ {α : Type} [Nonempty α] (lives : α → Prop) (agatha : α) (killed : α → α → Prop)
    (butler charles : α) (hates richer : α → α → Prop) (_ : ∃ X, lives X ∧ killed X agatha)
    (_ : lives agatha) (_ : lives butler) (_ : lives charles)
    (_ : ∀ X, lives X → X = agatha ∨ X = butler ∨ X = charles)
    (_ : ∀ X Y, killed X Y → hates X Y) (_ : ∀ X Y, killed X Y → ¬richer X Y)
    (_ : ∀ X, hates agatha X → ¬hates charles X) (_ : ∀ X, X ≠ butler → hates agatha X)
    (_ : ∀ X, ¬richer X agatha → hates butler X) (_ : ∀ X, hates agatha X → hates butler X)
    (_ : ∀ X, ∃ Y, ¬hates X Y) (_ : agatha ≠ butler), killed agatha agatha := by
  vampire [*]

/-! ## Sorts in other universes

A sort may live in any universe, including `Prop`: a binder over a proof type
is then a variable, not an antecedent. -/

theorem sort1 {α : Sort u} (R : α → α → Prop) (a b c : α)
    (trans : ∀ x y z, R x y → R y z → R x z) (ab : R a b) (bc : R b c) : R a c := by
  vampire [trans, ab, bc]

theorem sort2 (R : True → True → Prop) (a b c : True)
    (trans : ∀ x y z, R x y → R y z → R x z) (ab : R a b) (bc : R b c) : R a c := by
  vampire [trans, ab, bc]

/-! ## Structures and functions in higher-order problems

Projections of constructor applications are related by projection laws
(`proj1`, `proj2`); a structure with a dependent proof field gets ground
projection laws and an extensionality law over its data fields (`proj3`). Function extensionality uses Vampire's abstraction mode, and replay
binds the difference witness of `negative_extensionality` (`funext1`,
`funext2`). -/

theorem proj1 (marker : Nat) (accepts : (Nat → Nat) → Prop)
    (rule : ∀ p : (Nat → Nat) × Nat, p = ((fun x => x), marker) → accepts p.1) :
    accepts (fun x => x) := by
  vampire [rule]

theorem proj2 (accepts : (Nat → Nat) → Prop)
    (rule : ∀ p : (Nat → Nat) × Nat, p = ((fun x => x), 0) → accepts p.1) :
    accepts (fun x => x) := by
  vampire [rule]

structure IRVerifiedFunction (α β : Type) where
  mapping : α → β
  property : ∀ x, mapping x = mapping x

theorem proj3 {α β : Type} (f g : α → β) (hf : ∀ x, f x = f x) (hg : ∀ x, g x = g x)
    (equal : IRVerifiedFunction.mk f hf = IRVerifiedFunction.mk g hg)
    (accepts : (α → β) → Prop) (positive : accepts f) : accepts g := by
  vampire [equal, positive, hf, hg]

theorem funext1 (f g : Nat → Nat) (accepts : (Nat → Nat) → Prop)
    (positive : accepts f) (pointwise : ∀ x, f x = g x) : accepts g := by
  vampire [positive, pointwise]

theorem funext2 (f g : Nat → Nat → Nat) (accepts : (Nat → Nat → Nat) → Prop)
    (positive : accepts f) (pointwise : ∀ x y, f x y = g x y) : accepts g := by
  vampire [positive, pointwise]

/-! ## Inhabitation evidence

A sort is nonempty if an instance, a hint, the local context or a rendered
symbol of the problem provides an element: `IRBox` only through the global
constant `irTheBox` (`inh1`), `(α → β) × Nat` through the pair `(f, a)` of
the problem (`inh2`). Proof sorts get their proof as an element, so a
variable over them can be erased by resolution without the `grind` fallback
(`inh3`, `inh4`). A monomorphic problem renders `List α` without `α`
(`inh5`). In the case where a type is empty, a hint whose hypothesis was
simplified away is skipped (`inh1`). -/

structure IRBox where val : Nat
def irTheBox : IRBox := ⟨3⟩

theorem inh1 (P : Nat → Prop) (R : IRBox → Prop) (h1 : ∀ x y, P x ∨ R y) (h2 : ∀ y, ¬ R y)
    (h3 : ¬ P 0) (h4 : R irTheBox ∨ True) : False := by
  vampire [h1, h2, h3, h4]

theorem inh2 {α β : Type} (f g : α → β) (a b : Nat)
    (equal : (f, a) = (g, b)) (accepts : (α → β) → Prop) (positive : accepts f) : accepts g := by
  vampire [equal, positive]

section
set_option vampire.use_portfolio false
-- Without a usable `grind` fallback: the resolution handler must erase the
-- proof variable itself.
set_option vampire.grindMaxHeartbeats 1

theorem inh3 (P : Nat → Prop) (R : True → Prop) (h1 : ∀ x (t : True), P x ∨ R t)
    (h2 : ∀ t, ¬ R t) (h3 : ¬ P 0) : False := by
  vampire [h1, h2, h3]

theorem inh4 (Q : Prop) (q : Q) (P : Nat → Prop) (R : Q → Prop) (h1 : ∀ x (t : Q), P x ∨ R t)
    (h2 : ∀ t, ¬ R t) (h3 : ¬ P 0) : False := by
  vampire [h1, h2, h3]
end

theorem inh5 {α : Type} (xs : List α) (q : Prop) (h : ∀ ys : List α, ys ++ xs = ys ++ xs → q) : q := by
  vampire [h]

/-! ## Instances

In the `"monomorphize"` mode (tried as the alternative attempt,
`irAlternativeAttempt`) a polymorphic fact with instance arguments is
instantiated where it meets the problem, and constants are specialized to
their ground instances. In the default `"equations"` mode the fact stays polymorphic,
and the definitional equalities between its instance terms where it meets the
problem and the problem's own are exported as equations proved by `rfl`
(`ins2`: `instHAdd(toAdd(I)) = instHAdd(instAddNat)` for the synthesized
`IRComm ℕ` instance `I`). The two exports below show both forms. -/

theorem ins1 {α : Type} (xs ys zs : List α) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  vampire [List.append_assoc]

class IRComm (α : Type u) extends Add α where
  comm : ∀ a b : α, a + b = b + a
instance : IRComm Nat where comm := Nat.add_comm
theorem ir_add_comm {α : Type u} [IRComm α] (a b : α) : a + b = b + a := IRComm.comm a b

theorem ins2 (a b c : Nat) : a + (b + c) = (c + b) + a := by
  vampire [ir_add_comm]

/--
info: tf0:
tff(type_t0_Nat, type, t0_Nat: $tType).
tff(type_c0_hAdd, type, c0_hAdd: ((t0_Nat * t0_Nat) > t0_Nat)).
tff(type_c1_a, type, c1_a: t0_Nat).
tff(type_c2_b, type, c2_b: t0_Nat).
tff(type_c3_add, type, c3_add: ((t0_Nat * t0_Nat) > t0_Nat)).
tff(type_c4_zero, type, c4_zero: t0_Nat).
tff(type_c5_succ, type, c5_succ: (t0_Nat > t0_Nat)).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_hAdd(c1_a, c2_b) = c0_hAdd(c2_b, c1_a)))).
tff(f1_ir_add_comm_0, axiom, (! [X0: t0_Nat] : (! [X1: t0_Nat] : (c0_hAdd(X0, X1) = c0_hAdd(X1, X0))))).
tff(f2__specialized_ir_add_comm, axiom, (c0_hAdd(c1_a, c2_b) = c0_hAdd(c2_b, c1_a))).
tff(f3_add_comm_, axiom, (c0_hAdd(c1_a, c2_b) = c0_hAdd(c2_b, c1_a))).
tff(f4_add_comm_, axiom, (c0_hAdd(c2_b, c1_a) = c0_hAdd(c1_a, c2_b))).
tff(f5_comm_, axiom, (c0_hAdd(c2_b, c1_a) = c0_hAdd(c1_a, c2_b))).
tff(f6_comm_, axiom, (c0_hAdd(c1_a, c2_b) = c0_hAdd(c2_b, c1_a))).
tff(f7_implementation_0, axiom, (! [X0: t0_Nat] : (! [X1: t0_Nat] : (c0_hAdd(X0, X1) = c3_add(X0, X1))))).
tff(f8_equation_1, axiom, (! [X0: t0_Nat] : (c3_add(X0, c4_zero) = X0))).
tff(f9_equation_2, axiom, (! [X0: t0_Nat] : (! [X1: t0_Nat] : (c3_add(X0, c5_succ(X1)) = c5_succ(c3_add(X0, X1)))))).
-/
#guard_msgs (info) in
set_option vampire.irInstanceMode "monomorphize" in
set_option vampire.lawInstances false in
example (a b : Nat) : a + b = b + a := by
  vampire_export [ir_add_comm]
  sorry

/--
info: tf1:
tff(type_t1_HAdd, type, t1_HAdd: ($tType * $tType * $tType) > $tType).
tff(type_t3_Nat, type, t3_Nat: $tType).
tff(type_t2_Add, type, t2_Add: $tType > $tType).
tff(type_t0_IRComm, type, t0_IRComm: $tType > $tType).
tff(type_c0_hAdd, type, c0_hAdd: !>[T0: $tType, T1: $tType, T2: $tType]: ((t1_HAdd(T0, T1, T2) * T0 * T1) > T2)).
tff(type_c1_instHAdd, type, c1_instHAdd: !>[T0: $tType]: (t2_Add(T0) > t1_HAdd(T0, T0, T0))).
tff(type_c3_instAddNat, type, c3_instAddNat: t2_Add(t3_Nat)).
tff(type_c4_a, type, c4_a: t3_Nat).
tff(type_c5_b, type, c5_b: t3_Nat).
tff(type_c2_toAdd, type, c2_toAdd: !>[T0: $tType]: (t0_IRComm(T0) > t2_Add(T0))).
tff(type_c6_instIRCommNat, type, c6_instIRCommNat: t0_IRComm(t3_Nat)).
tff(type_c7_add, type, c7_add: ((t3_Nat * t3_Nat) > t3_Nat)).
tff(type_c8_zero, type, c8_zero: t3_Nat).
tff(type_c9_succ, type, c9_succ: (t3_Nat > t3_Nat)).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), c4_a, c5_b) = c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), c5_b, c4_a)))).
tff(f1_ir_add_comm, axiom, (! [T0: $tType] : (! [X0: t0_IRComm(T0)] : (! [X1: T0] : (! [X2: T0] : (c0_hAdd(T0, T0, T0, c1_instHAdd(T0, c2_toAdd(T0, X0)), X1, X2) = c0_hAdd(T0, T0, T0, c1_instHAdd(T0, c2_toAdd(T0, X0)), X2, X1))))))).
tff(f2__specialized_ir_add_comm, axiom, (c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), c4_a, c5_b) = c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), c5_b, c4_a))).
tff(f3_add_comm_, axiom, (! [X0: t3_Nat] : (! [X1: t3_Nat] : (c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), X0, X1) = c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), X1, X0))))).
tff(f4_comm_, axiom, (! [T0: $tType] : (! [X0: t0_IRComm(T0)] : (! [X1: T0] : (! [X2: T0] : (c0_hAdd(T0, T0, T0, c1_instHAdd(T0, c2_toAdd(T0, X0)), X1, X2) = c0_hAdd(T0, T0, T0, c1_instHAdd(T0, c2_toAdd(T0, X0)), X2, X1))))))).
tff(f5_instance_eq_0, axiom, (c1_instHAdd(t3_Nat, c2_toAdd(t3_Nat, c6_instIRCommNat)) = c1_instHAdd(t3_Nat, c3_instAddNat))).
tff(f6_instance_eq_1, axiom, (c2_toAdd(t3_Nat, c6_instIRCommNat) = c3_instAddNat)).
tff(f7_implementation_0, axiom, (! [X0: t3_Nat] : (! [X1: t3_Nat] : (c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c3_instAddNat), X0, X1) = c7_add(X0, X1))))).
tff(f8_equation_1, axiom, (! [X0: t3_Nat] : (c7_add(X0, c8_zero) = X0))).
tff(f9_equation_2, axiom, (! [X0: t3_Nat] : (! [X1: t3_Nat] : (c7_add(X0, c9_succ(X1)) = c9_succ(c7_add(X0, X1)))))).
tff(f10_discovery_0_ir_add_comm, axiom, (! [X0: t3_Nat] : (! [X1: t3_Nat] : (c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c2_toAdd(t3_Nat, c6_instIRCommNat)), X0, X1) = c0_hAdd(t3_Nat, t3_Nat, t3_Nat, c1_instHAdd(t3_Nat, c2_toAdd(t3_Nat, c6_instIRCommNat)), X1, X0))))).
-/
#guard_msgs (info) in
set_option vampire.irInstanceMode "equations" in
set_option vampire.lawInstances false in
example (a b : Nat) : a + b = b + a := by
  vampire_export [ir_add_comm]
  sorry

/-! ## Instance unfolding equations

A class operation at a structural instance unfolds definitionally to the
operation it lifts; the prover gets `∀ f g x, sup f g x = sup (f x) (g x)` as
an equation proved by `rfl` (`iu1`). -/

class IRSup (α : Type) where
  sup : α → α → α

instance instIRSupFun {α β : Type} [IRSup β] : IRSup (α → β) where
  sup f g := fun x => IRSup.sup (f x) (g x)

theorem iu1 {α β : Type} [IRSup β] (comm : ∀ a b : β, IRSup.sup a b = IRSup.sup b a)
    (f g : α → β) (x : α) : IRSup.sup f g x = IRSup.sup g f x := by
  vampire [comm]

/-! ## First-order encoding of higher-order problems

A higher-order problem is also searched in a first-order encoding (TF0 if
ground, TF1 if polymorphic): function types as `Arrow` sorts and predicate
types as `Pred` sorts, `app`/`appP` symbols, partial applications and lifted
λs as constants with their defining axioms, and extensionality. These run the
encoded attempt first. -/

section
set_option vampire.irEncodingFirst true

theorem enc1 (f g : Nat → Nat) (accepts : (Nat → Nat) → Prop)
    (positive : accepts f) (pointwise : ∀ x, f x = g x) : accepts g := by
  vampire [positive, pointwise]

-- A λ with a `Prop` result: the sort `Arrow(ℕ, $o)`.
theorem enc2 (P : (Nat → Prop) → Prop) (h : P (fun x => x = 0)) : P (fun y => 0 = y) := by
  vampire [h]

-- A polymorphic problem is encoded into TF1: the λ of the polymorphic lemma
-- becomes a lifted constant over its type parameter, `lam(T0)`.
theorem ir_map_id' {α : Type u} (xs : List α) : List.map (fun x => x) xs = xs := List.map_id' xs

theorem enc4 (ys : List Nat) (zs : List Bool) :
    List.map (fun x => x) ys = ys ∧ List.map (fun x => x) zs = zs := by
  vampire [ir_map_id']

-- A quantified function variable instantiated by a lifted λ.
theorem enc3 (xs : List Nat) (h : ∀ f : Nat → Nat, List.map f xs = xs) :
    List.map (fun x => x + 1) xs = xs := by
  vampire [h]
end

/-! ## The `grind` fallback over nonempty sorts

A portfolio strategy may end with a step that the fallback proves: a ground
contradiction between universal clauses over a sort. `grind` needs an element
of the sort and the clauses instantiated at it; the fallback's retry adds
both. -/

open Lean Elab Tactic in
example (t : NonemptyType) (q p : t.type → Prop) (h0 : ∀ x, ¬ q x)
    (h1 : ∀ x, p x ∨ q x) (h2 : ∀ x, ¬ p x) : False := by
  fail_if_success grind
  run_tac do
    let some goal ← VampireHammer.Backend.withNonemptyWitnesses (← getMainGoal)
      | throwError "no witnesses added"
    replaceMainGoal [goal]
  grind

/-! ## Polarity flipping, quantifier witnesses and choice

`--random_polarities` makes Vampire flip predicates (`consistent_polarity_flipping`);
replay rebinds a flipped `p` to `fun x̄ => ¬ p x̄` from the first flipping
step on (`rp1`, `rp2`). An existential inside a `Prop` equation yields a
quantifier witness, bound to `quantifierWitness` (`qw1`). With
`--choice_reasoning`, Vampire instantiates the choice definition of an input
symbol, which replay finds among the facts (`ch1`). -/

section
set_option vampire.use_portfolio false
set_option vampire.irOptions "--random_polarities on"

theorem rp1 {α : Type} (p q r : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : ∀ x, q x → r x)
    (h₃ : p a) : r a := by
  vampire [h₁, h₂, h₃]

theorem rp2 {α : Type} (p q : α → Prop) (f : α → α) (a : α) (h₁ : ∀ x, p x ∨ q (f x))
    (h₂ : ∀ x, ¬ q x) (h₃ : ∀ x, p x → q x) : False := by
  vampire [h₁, h₂, h₃]

-- A flipped prover symbol: the predicate naming the conditional.
theorem rp3 (P Q R : Prop) [Decidable P] (negative : ¬ P) (value : R) :
    if P then Q else R := by
  vampire [negative, value]
end

section
set_option vampire.irEncoding false

theorem qw1 (i : Type) (a : i) (p : i → (i → i) → Prop)
    (side : i → Prop) (ex : ∀ x, side x ∨ ((∃ F, p x F) = True))
    (neg : ∀ x F, ¬p x F) (neg_side : ∀ x, ¬side x) : False := by
  vampire [ex, neg, neg_side]

set_option vampire.timeLimit 10 in
set_option vampire.irOptions "--choice_reasoning on" in
theorem ch1 (i : Type) (a : i) (p : i → Prop) (eps : (i → Prop) → i)
    (hdef : ∀ (P : i → Prop) x, P x → P (eps P)) (pa : p a) : p (eps p) := by
  vampire [hdef, pa]
end

/-! ## Equality proxies and higher-order certificate terms

With `--equality_proxy RSTC`, a TF1 resolution certificate instantiates a type
variable with a sort term (`X0 ↦ t1_List(X0)`); sort names in certificates
resolve to the sort locals (`eqp1`). A TH0 certificate may instantiate a
variable with a λ whose binder has a sort type (`^[Y0 : t0_i > $o]: a`) under
`--choice_ax` (`hoc1`). Vampire's `fool_elimination` reorients equations under
binders (`P (λx. x = c)` to `P (λy. c = y) = $true`); the fallback normalizes
the orientation (`ori1`). -/

section
set_option vampire.use_portfolio false

set_option vampire.irOptions "--equality_proxy RSTC" in
theorem eqp1 (zs : List Nat) (h : zs ≠ []) : ∃ y ys, zs = y :: ys := by
  vampire [ir_cons_of_ne_nil, h]

set_option vampire.irEncoding false in
set_option vampire.irOptions "--choice_ax on" in
theorem hoc1 (i : Type) (a : i) (p : i → Prop) (pa : p a) : ∃ c : (i → Prop) → i, p (c p) := by
  vampire [pa]

-- No element of `α`: the nonempty case is refuted; in the empty case all
-- functions out of `α` are equal, so `accepts f` gives `accepts g`.
theorem emp1 {α : Type} (f g : α → α) (accepts : (α → α) → Prop) (positive : accepts f)
    (pointwise : ∀ x, f x = g x) : accepts g := by
  vampire [positive, pointwise]

set_option vampire.irEncoding false in
theorem ori1 (P : (Nat → Prop) → Prop) (h : P (fun x => x = 0)) : P (fun y => 0 = y) := by
  vampire [h]
end

/-! ## Direct proof

Easy goals are closed from the selected facts without calling Vampire: here
the executable does not exist. -/

section
set_option vampire.directProof true
set_option vampire.executable "/nonexistent/vampire"

theorem dp1 (P Q : Nat → Prop) (h : ∀ n, P n → Q n) (p : P 3) : Q 3 := by
  vampire [h, p]
end

/-! ## Proof cache

The same call on the same goal is answered from the cache: Vampire runs once
for the two theorems below (counted by the wrapper script). -/

#eval show IO Unit from do
  IO.FS.createDirAll "artifacts"
  IO.FS.writeFile "artifacts/vampire-count" ""

section
set_option vampire.executable "Tests/testdata/scripts/counting-vampire.sh"
set_option vampire.diskCache false
-- Sequential elaboration: parallel theorem elaboration would run both
-- searches before either proof is stored.
set_option Elab.async false

theorem cache1 {α : Type} (p q r : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : ∀ x, q x → r x)
    (h₃ : p a) : r a := by
  vampire [h₁, h₂, h₃]

theorem cache2 {α : Type} (p q r : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : ∀ x, q x → r x)
    (h₃ : p a) : r a := by
  vampire [h₁, h₂, h₃]
end

#eval show IO Unit from do
  let runs := (← IO.FS.readFile "artifacts/vampire-count").splitOn "\n" |>.filter (· ≠ "")
  unless runs.length == 1 do throw <| IO.userError s!"expected one Vampire run, got {runs.length}"

/-! A completed model answers identical focused and wide queries. The
positive cache is disabled, so the count measures route-level reuse. -/
#eval IO.FS.writeFile "artifacts/vampire-count" ""

section
set_option vampire.executable "Tests/testdata/scripts/counting-vampire.sh"
set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.decomposeGoals false
set_option vampire.datatypes false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 3

example (_p : Prop) : True := by
  fail_if_success have : _p := by vampire only []
  trivial
end

#eval show IO Unit from do
  let runs := (← IO.FS.readFile "artifacts/vampire-count").splitOn "\n" |>.filter (· ≠ "")
  unless runs.length == 1 do
    throw <| IO.userError s!"expected one Vampire run for the shared model verdict, got {runs.length}"

/-! Export completeness. A structure gets its eta law (`eta1`). A `Decidable`
binder over a quantified proposition, which the IR cannot quantify over, gets
the classical variant (`dec1`). A type-family binder is instantiated where the
lemma meets the problem (`fam1`). A type synonym is the type it stands for,
and an instance transported along it is the original instance (`syn1`). -/

theorem eta1 (p q : Nat × Nat) (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := by
  vampire [h₁, h₂]

theorem ir_not_not {a : Prop} [Decidable a] : ¬¬a ↔ a := Decidable.not_not

theorem dec1 (p q : Prop) (h : ¬¬(p ∧ q)) : q := by
  vampire [h, ir_not_not]

def irUpdate {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α) (b : β a) :
    ∀ x, β x := fun x => if h : x = a then h ▸ b else f x

theorem ir_update_same {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α)
    (b : β a) : irUpdate f a b a = b := by simp [irUpdate]

theorem fam1 (f : Nat → Nat) (b : Nat) (P : Nat → Prop) (h : P b) : P (irUpdate f 3 b 3) := by
  vampire [h, ir_update_same]

def IRSyn (α : Type) := α
instance irSynAdd {α : Type} [Add α] : Add (IRSyn α) := ‹Add α›
class IRAddLeftCancel (α : Type) [Add α] : Prop where
  cancel : ∀ a b c : α, a + b = a + c → b = c

theorem syn1 {α : Type} [Add α] [IRAddLeftCancel α] : IRAddLeftCancel (IRSyn α) := by
  vampire

/-! A proof inside a term is one symbol, and proofs of one proposition are the
same symbol (`prf1`). A Prop-valued class or structure gets its introduction
law, its constructor (`intro1`). -/

theorem prf1 {α : Type} (a : α) (l : List α) (ha : a ∈ l) (h₁ : l ≠ [])
    (h : a = l.getLast (List.ne_nil_of_mem ha)) : a = l.getLast h₁ := by
  vampire [h]

class IRBoth (p q : Prop) : Prop where
  left : p
  right : q

theorem intro1 (p q : Prop) (hp : p) (hq : q) : IRBoth p q := by
  vampire [hp, hq]

/-! The case of an empty type (`EmptyDomains.closeEmpty`): every closed term of a
function type out of it, not only the locals, is the canonical function, and
nothing stating the emptiness is left for the hammer, whose sorts are
nonempty (`emp2`). -/

open Lean Meta Elab Tactic in
elab "ir_close_empty" : tactic => withMainContext do
  let some h := (← getLCtx).findFromUserName? `h | throwError "no h"
  let some α := (← getLCtx).findFromUserName? `α | throwError "no α"
  match ← VampireHammer.EmptyDomains.closeEmpty (← getMainGoal) α.toExpr h.fvarId with
  | none => replaceMainGoal []
  | some goal =>
    for decl in ← goal.withContext getLCtx do
      if decl.isImplementationDetail then continue
      if decl.type.isAppOf ``Nonempty || (decl.type.isAppOf ``Not && decl.type.appArg!.isAppOf ``Nonempty) then
        throwError "the emptiness assumption {decl.userName} was left for the hammer"
    replaceMainGoal [goal]

theorem emp2 {α β : Type} (f : α → β) (g : β → α) (h : ¬ Nonempty α) : g ∘ f = id := by
  ir_close_empty

/-! An application with a proof argument is the same symbol in a lemma, over
a bound proof, and in the goal, over a concrete one at the goal's types
(`gen1`). A type binder behind a term binder becomes a type parameter
(`hoist1`). -/

noncomputable def irPick {α : Type} (h : Nonempty α) : α := Classical.choice h

theorem ir_pick_fixed {α : Type} (h : Nonempty α) (p : α → Prop) (a : α)
    (all : ∀ x, p x) : p (irPick h) := all _

theorem gen1 {α : Type} (a : α) (p : α → Prop) (all : ∀ x, p x) : p (irPick ⟨a⟩) := by
  vampire [ir_pick_fixed, all]

theorem ir_cond_same {c : Prop} [Decidable c] {α : Type} (t : α) : (if c then t else t) = t := by
  split <;> rfl

theorem hoist1 (n : Nat) (q : Prop) [Decidable q] (P : Nat → Prop) (h : P n) :
    P (if q then n else n) := by
  vampire [ir_cond_same, h]

/-! A goal over a type family `β : α → Type` and dependent functions, encoded
through `PSigma β` (`IR/Fibers`): the equations in the fibers `β a` and
`β x` become equations of packed pairs. -/

def irUpd {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α) (b : β a) :
    ∀ x, β x := fun x => if h : x = a then h ▸ b else f x

theorem irUpd_self {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α) (b : β a) :
    irUpd f a b a = b := by simp [irUpd]

theorem irUpd_ne {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α) (b : β a)
    (x : α) (h : x ≠ a) : irUpd f a b x = f x := by simp [irUpd, h]

theorem fib1 {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) (a : α) (b : β a)
    (p : ∀ a, β a → Prop) (h₁ : p a b) (h₂ : ∀ x, x ≠ a → p x (f x)) :
    ∀ x, p x (irUpd f a b x) := by
  vampire [irUpd_self, irUpd_ne, h₁, h₂]

theorem fib2 {α : Type} {β : α → Type} [DecidableEq α] (f g : ∀ a, β a) (a : α)
    (h : ∀ x, x ≠ a → g x = f x) : irUpd f a (g a) = g := by
  vampire [irUpd_self, irUpd_ne, h]

/-! Emptiness passes back through a function: in the case where `β` is empty,
so is `α` (`f : α → β`), and `h` is false. -/

theorem emp3 {α β : Type} (f : α → β) (P : β → Prop) (h : ¬∀ x : α, False) (all : ∀ y, P y) :
    ∃ y, P y := by
  vampire [all]

/-! Numerals are compared by evaluation (`Structures.numeralFacts`): `0 < 2`
is not a consequence of the hint alone. -/

theorem num1 (n : Nat) : 2 ≤ n → 0 < n := by
  vampire [Nat.lt_of_lt_of_le]

/-! A premise concluding `P t` for a predicate binder `P` is instantiated with
the goal's motive (`Instances.motiveInstances`): `P := fun y => y * y = a * a`. -/

def irAbs (x : Int) : Int := if 0 ≤ x then x else -x

theorem irAbs_cases (P : Int → Prop) (x : Int) (h₁ : P x) (h₂ : P (-x)) : P (irAbs x) := by
  unfold irAbs; split <;> assumption

theorem mot1 (a : Int) : irAbs a * irAbs a = a * a := by
  vampire [irAbs_cases, Int.neg_mul_neg]

/-! No replayed proof may depend on `sorry`. Elaboration errors inside a
handler's tactic script used to be recovered as `sorry`. -/

open Lean in
run_meta do
  for theorem_ in [``t1, ``t2, ``t3, ``t4, ``t5, ``t6, ``e1, ``e2, ``e3, ``e4, ``e5, ``n1, ``n2, ``n3,
      ``n4, ``n5, ``a1, ``fool1, ``fool2, ``fool3, ``ite1, ``ite2, ``ite3, ``dom1, ``dom2, ``dom3, ``dom4, ``echo1, ``echo2, ``echo3,
      ``defer1, ``split1, ``split2, ``goal1, ``sort1, ``sort2,
      ``proj1, ``proj2, ``proj3, ``funext1, ``funext2,
      ``inh1, ``inh2, ``inh3, ``inh4, ``inh5,
      ``ins1, ``ins2, ``iu1,
      ``enc1, ``enc2, ``enc3, ``enc4, ``dp1, ``cache1, ``cache2,
      ``rp1, ``rp2, ``rp3, ``qw1, ``ch1, ``eqp1, ``hoc1, ``emp1, ``ori1, ``eta1, ``dec1, ``fam1, ``syn1, ``prf1, ``intro1, ``emp2, ``gen1, ``hoist1, ``fib1, ``fib2, ``emp3, ``num1, ``mot1] do
    if (← collectAxioms theorem_).contains ``sorryAx then
      throwError "{theorem_} depends on sorryAx"

/-! AVATAR in a polymorphic dialect. Vampire splits `∀ α x, PA α x ∨ qA` into
the components `qA` and `∀ α x, PA α x`; the second quantifies over a type,
which the decoder keeps out of the IR and the replay binds as a Lean `Prop`. -/

opaque ir_avatar_P : (α : Type) → α → Prop
opaque ir_avatar_q : Prop
opaque ir_avatar_r : Prop

-- No instances, so the problem stays polymorphic; no portfolio, so the
-- default strategy (with AVATAR) runs.
set_option vampire.irInstances false in
set_option vampire.use_portfolio false in
theorem t_polymorphic_avatar (h₁ : ∀ (α : Type) (x : α), ir_avatar_P α x ∨ ir_avatar_q)
    (h₂ : ir_avatar_q → ir_avatar_r) (h₃ : ¬ ir_avatar_P Nat 0) : ir_avatar_r := by
  vampire [h₁, h₂, h₃]
