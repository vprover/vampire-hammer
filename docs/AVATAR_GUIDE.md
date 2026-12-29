# AVATAR replay

AVATAR splits first-order search into components and combines their results
with a propositional SAT refutation.

Replay stores an AVATAR clause as
`AClause.Holds regular avatar`: the disjunction of the regular literals and
the AVATAR assumptions. Regular literals are ordered and occurrence-sensitive.
AVATAR assumptions have set semantics; transport checks membership in both
directions. Regular-clause permutations require a separate checked step.

Component definitions and split certificates connect the propositional names
to their first-order formulas. The direct split handler follows the
certificate's variable bindings even when the component quantifiers appear
in a different order. It checks each argument's type, consumes each component
binder exactly once per occurrence and checks the resulting literal
permutation. See the [split tests](../Tests/Backend/AvatarDirectTests.lean).

SAT conversion checks the mapping from propositional names to components.
SAT refutation uses checked propagation, LRAT reflection or `bv_decide`.

| Implementation | Purpose |
| --- | --- |
| [Clause.lean](../VampireHammer/Clause.lean) | Clause interfaces and transport |
| [IR/Proof/Decode.lean](../VampireHammer/IR/Proof/Decode.lean) | Certificate decoding |
| [Backend/Avatar.lean](../VampireHammer/Backend/Avatar.lean) | Component and split rules |
| [Backend/Sat.lean](../VampireHammer/Backend/Sat.lean) | SAT conversion and refutation |

Use `(irOptions := "--avatar off")` to request a first-order proof without AVATAR.
SAT replay limits are listed in the [option reference](TACTIC_OPTIONS.md).
