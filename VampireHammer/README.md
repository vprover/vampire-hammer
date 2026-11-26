# Module map

Import `VampireHammer` to use the tactics.

| Entry point | Purpose |
| --- | --- |
| [IR/](IR.lean) | The `vampire` tactic: export through the polymorphic IR, search, proof decoding and replay ([IR/Frontend.lean](IR/Frontend.lean)) |
| [Options.lean](Options.lean) | Configuration names and defaults |
| [Premise.lean](Premise.lean) | Base premise collection (hints, `*`, `defeq`, `unfold`) |
| [Export/](Export/) | Premise enrichment (`Export/Premises.lean`), direct proofs, search budgets and parallelism |
| [GoalPreparation.lean](GoalPreparation.lean), [GoalDecomposition.lean](GoalDecomposition.lean), [EmptyDomains.lean](EmptyDomains.lean) | Goal handling around the search |
| [SourceNormalization.lean](SourceNormalization.lean), [UnfoldingPlan.lean](UnfoldingPlan.lean) | Normalization of source facts |
| [Lemma.lean](Lemma.lean) | The fact type of premise collection, and small meta utilities |
| [TSTP.lean](TSTP.lean) | TPTP parser interface |
| [Backend/](Backend/README.md) | Individual inference handlers |
| [Clause.lean](Clause.lean) | Clause and AVATAR proof interfaces |

See the [IR design](../docs/IR_DESIGN.md) for the overall flow.
