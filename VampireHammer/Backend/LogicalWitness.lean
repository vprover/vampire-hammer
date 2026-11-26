/-! Shared classical choice interpretation for typed THF terms and quantified
proxy reconstruction. This module is independent of inference dispatch. -/
namespace VampireHammer.Backend

/-- The sorts of the IR route's local signature are `T : NonemptyType`, whose
types `T.type` are nonempty by construction. Core Lean has no instance for
this; without it, instance synthesis (`quantifierWitness`, `differenceWitness`,
`Classical.choice`) fails on every such sort. -/
instance instNonemptyNonemptyTypeType (T : NonemptyType.{u}) : Nonempty T.type := T.property

noncomputable def quantifierWitness {α : Sort _} [Nonempty α] (predicate : α → Prop) : α :=
  Classical.epsilon predicate

theorem quantifierWitness_spec {α : Sort _} [Nonempty α] (predicate : α → Prop)
    (h : ∃ x, predicate x) : predicate (quantifierWitness predicate) :=
  Classical.epsilon_spec_aux _ predicate h

end VampireHammer.Backend
