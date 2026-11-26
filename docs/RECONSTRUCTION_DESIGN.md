# Proof reconstruction

Replay decodes Vampire's TSTP proof into the IR and reconstructs it in a
local Lean signature, whose symbols are then instantiated with their meanings
(`IR/Replay.lean`).

| Boundary | Check |
| --- | --- |
| Input facts | Parsed formulas agree with the supplied Lean proofs |
| Fresh symbols | Definitions or witnesses have a checked interpretation |
| Derived nodes | A handler proves the displayed conclusion from its parents |
| Clause transport | Literal positions, substitutions and side conditions agree |
| Final import | The refutation proves the original Lean goal |

Each derived node is a local lemma over parent hypotheses, applied to the
stored parent proofs. Explicit result-type hints keep later steps from
repeatedly expanding the accumulated proof DAG. Clause conversion happens
inside the local lemma.

Regular clauses use ordered literal lists; AVATAR assumptions have separate
set semantics. Unsupported direct inferences may use an isolated `grind`
check. Vampire's reported success alone is never accepted as a proof.

Entry points are [IR/Proof/Decode.lean](../VampireHammer/IR/Proof/Decode.lean),
[IR/Replay.lean](../VampireHammer/IR/Replay.lean) and the
[inference backend](../VampireHammer/Backend/README.md).
