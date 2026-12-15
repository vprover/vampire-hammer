import VampireHammer

open Lean Meta VampireHammer

namespace SelectedGuardTests

set_option vampire.onlyFacts true
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.executable "/no-vampire-for-direct-proof-tests"

opaque Object : Type
opaque point : Object → Nat → Nat
opaque good : Nat → Prop
opaque acts : Nat → Prop
opaque shift : Nat → Object → Object := fun _ x => x
opaque move : Nat → Nat → Nat

-- The two conditional rewrites both need the guard introduced after
-- applying ext. A second side condition comes from a selected proposition.
example (f : Object) (c : Nat)
    (ext : ∀ a b, (∀ s, good s → point a s = point b s) → a = b)
    (map : ∀ a u s, acts u → good s → point (shift u a) s = point a (move u s))
    (fixed : ∀ u s, good s → point f (move u s) = point f s)
    (law : ∀ u, acts u) :
    shift c f = f := by
  fail_if_success vampire only [ext, map, fixed]
  fail_if_success vampire only [ext, map, law]
  vampire only [ext, map, fixed, law]

-- An unselected proof of the guard cannot help a stronger extensionality
-- principle that introduces only the index.
example (f : Object) (c : Nat)
    (ext : ∀ a b, (∀ s, point a s = point b s) → a = b)
    (map : ∀ a u s, good s → point (shift u a) s = point a (move u s))
    (fixed : ∀ u s, good s → point f (move u s) = point f s)
    (all : ∀ s, good s) :
    shift c f = f := by
  fail_if_success vampire only [ext, map, fixed]
  exact ext _ _ fun s => (map f c s (all s)).trans (fixed c s (all s))

end SelectedGuardTests
