import VampireHammer

/-! Constructor facts of non-recursive datatypes (`Datatypes.sumFacts`): a sum
or enumeration the problem mentions, also through a type synonym such as
`WithTop α := Option α`, gets exhaustiveness, distinctness and injectivity as
ordinary axioms. Each proof below needs one of them and is replayed. -/

-- Exhaustiveness.
example (x : Option Nat) (h : x ≠ none) : ∃ y, x = some y := by vampire

-- Exhaustiveness of a type with two universe parameters.
example (x : Sum Nat Bool) (h : ∀ n, x ≠ Sum.inl n) : ∃ b, x = Sum.inr b := by vampire

-- Injectivity.
example (a b : Nat) (h : some a = some b) : a = b := by vampire

-- Distinctness.
example (a : Nat) (x : Option Nat) (h : x = some a) : x ≠ none := by vampire

-- An enumeration with more constructors than a recursive datatype may have
-- (at most 16 for sums and enumerations).
inductive SumFactsColor | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11

example : SumFactsColor.c3 ≠ SumFactsColor.c9 := by vampire

example (x : SumFactsColor) (h : x = .c11) : x ≠ .c5 := by vampire
