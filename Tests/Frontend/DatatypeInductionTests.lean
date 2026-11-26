import VampireHammer

/-! Structural induction through Vampire's datatypes (`vampire.datatypes`).
Each goal needs induction or the constructors' distinctness and injectivity;
replay proves Vampire's induction formulas from the recursors and its
datatype inferences from the constructor laws.

Needs a Vampire build whose TPTP parser accepts `datatype` units. -/

set_option vampire.datatypes true

def iapp {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: iapp xs ys

theorem iapp_nil {α : Type} (ys : List α) : iapp [] ys = ys := rfl
theorem iapp_cons {α : Type} (x : α) (xs ys : List α) : iapp (x :: xs) ys = x :: iapp xs ys := rfl

-- 1. ground list
example (xs : List Nat) : iapp xs [] = xs := by
  vampire only [iapp_nil, iapp_cons]

-- 2. local type variable (needs an inhabitant, see EmptyDomains)
example {α : Type} [Nonempty α] (xs : List α) : iapp xs [] = xs := by
  vampire only [iapp_nil, iapp_cons]

-- 3. associativity
example (xs ys zs : List Nat) : iapp (iapp xs ys) zs = iapp xs (iapp ys zs) := by
  vampire only [iapp_nil, iapp_cons]

-- 4. Nat with literals
def iadd : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => iadd n m + 1

theorem iadd_zero (m : Nat) : iadd 0 m = m := rfl
theorem iadd_succ (n m : Nat) : iadd (n + 1) m = iadd n m + 1 := rfl

example (n : Nat) : iadd n 0 = n := by
  vampire only [iadd_zero, iadd_succ]

-- 5. user-defined tree
inductive ITree where
  | leaf
  | node (l r : ITree)

def ITree.mirror : ITree → ITree
  | .leaf => .leaf
  | .node l r => .node r.mirror l.mirror

theorem imirror_leaf : ITree.leaf.mirror = .leaf := rfl
theorem imirror_node (l r : ITree) : (ITree.node l r).mirror = .node r.mirror l.mirror := rfl

example (t : ITree) : t.mirror.mirror = t := by
  vampire only [imirror_leaf, imirror_node]

-- 6. distinctness and injectivity, no induction
example (x : Nat) (xs : List Nat) : x :: xs ≠ [] := by
  vampire only []

example (x y : Nat) (xs ys : List Nat) (h : x :: xs = y :: ys) : x = y := by
  vampire only [h]

-- 7. term algebra inferences (rules) and axioms
inductive DTr where
  | lf
  | nd (l r : DTr)

example (a b : Nat) (h : Nat.succ a = Nat.succ b) : a = b := by
  vampire only [h]

example (l r : DTr) (h : DTr.nd l r = DTr.lf) : False := by
  vampire only [h]

example (a b c d : DTr) (h : DTr.nd a b = DTr.nd c d) : b = d := by
  vampire only [h]

example (a b : DTr) (h : a ≠ b) : DTr.nd a a ≠ DTr.nd b b := by
  vampire only [h]

set_option vampire.irOptions "--term_algebra_rules off" in
set_option vampire.use_portfolio false in
example (a b c d : DTr) (h : DTr.nd a b = DTr.nd c d) (h' : a = DTr.lf) : c ≠ DTr.nd b d := by
  vampire only [h, h']
