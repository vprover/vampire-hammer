# Clause-guided premise selection

A short Vampire search can reveal an intermediate obligation that is absent
from the Lean goal. For example, resolving `¬p xs` with
`∀ a, a.reverse.reverse = a → p a` exposes `xs.reverse.reverse ≠ xs`. The hammer
can now look up lemmas about `List.reverse` and let Vampire choose a proof.

## Run the experiment

```sh
lake build vampireFeedback
lake lean Examples/Experiments/ClauseFeedback.lean
python3 -B Tests/Python/test_clause_feedback.py
```

The optional Lake target reuses the pinned sources and builds a second
executable at `.lake/vampire/feedback-build/vampire`. The regular build and
binary stay unchanged. Run the target again after editing the instrumentation.
For a custom `vampire.executable`, point it at a build containing the feedback
hooks. An ordinary custom binary can still prove a goal but supplies no
clauses for selection.

```lean
import VampireHammer

set_option vampire.clauseFeedback true
set_option vampire.feedbackSeconds 2
set_option vampire.feedbackLemmas 8
```

A single call can use `vampire (clauseFeedback := true) [h, *]`.
Feedback is off by default. Both `vampire only` and `vampire.onlyFacts`
disable it, even when requested explicitly. Leave those settings in place for
fixed-premise comparisons. The [example](../Examples/Experiments/ClauseFeedback.lean)
checks both restrictions on retrieval and proof provenance.

For the termination-aware strategy, enable both switches. The two strategies
share the same search settings and allow up to 32 additional lemmas per round.

```lean
set_option vampire.clauseFeedback true
set_option vampire.terminationAwareFeedback true
set_option vampire.feedbackLemmas 32
```

Set `vampire.terminationAwareFeedback false` to compare with the original
strategy at the same lemma limit. To try the example with the second strategy,
run `lake lean Examples/Experiments/ClauseFeedback.lean -- -Dweak.vampire.terminationAwareFeedback=true`.

## What happens on failure

1. Use the first focused search as the probe when it runs. The usual one-second
   focused limit still applies. Otherwise probe the wide export. Use at most
   `feedbackSeconds` and at most half the remaining finite `timeLimit`.
   Set `vampire.focusedSearch false` to allow a longer probe.
   Unspent search time stays available. As with other exports,
   Lean selection and translation have their own heartbeat limit. The probe
   keeps predicates that preprocessing could eliminate, uses maximal-literal
   selection and turns off AVATAR splitting to preserve goal ancestry.
2. If the probe proves the goal, decode, validate and replay its proof
   immediately. On a timeout, give-up or model, retrieve up to eight sampled
   clauses per ranking. A model establishes that the current export has insufficient
   premises for a refutation.
3. Match exact tokens against the symbol table of that rendering and read
   their Lean interpretations. Unknown names, Skolem symbols and local
   variables yield no lookup keys. Search the defining modules and namespaces
   of up to twelve strong symbols, plus earlier theorems in the current file.
   Imported theorems are grouped by namespace lazily per environment.
4. Rank theorem statements by the sum of their matching symbols' best clause
   scores, discounting depth and new symbols. Skip duplicates, the target
   declaration and its dependents. By default, take up to eight theorems
   (configurable up to 32). A zero lemma or time limit for feedback skips
   the probe.
5. Extend the checked wide signature with the selected Lean proofs. Try the
   strengthened renderings alongside the original attempts, with the remaining
   search budget. Empty or unusable feedback keeps the ordinary attempts.
   Only theorem statements checked against their Lean proofs enter the new
   export. The sampled clauses never become axioms.

## What makes a clause useful

The [sampler](../vendor/vampire-feedback/ClauseFeedback.cpp) considers
nonempty, goal-derived clauses with
at most four literals, weight at most 64 and fewer than 384 bytes of text.
Pure theory descendants are excluded. The original strategy samples the active
set. It ranks consequences produced during
search above preprocessed input, then rewards unit clauses, fewer literals,
low weight, groundness and independence from splits. This is a heuristic.
A short repeated clause can still be less useful than a longer one.

Each worker keeps a fixed-size sample of distinct clause texts. A failed
worker writes its best entries first to a nonblocking pipe. The parent
merges available samples across restarts. A full pipe can drop entries.
A worker returning a model includes its sample in the usual result file.
A refutation contains no feedback. Only the probe process receives
`VAMPIRE_HAMMER_FEEDBACK`. A value of `1` selects the original sampler.
Its protocol uses TPTP comments.

```text
% VH_FEEDBACK 1
% VH_CLAUSE 291 ~c0_link(c2_x)
% VH_CLAUSE 131 ~c1_goal(c2_x)
```

## Termination-aware ranking

With `VAMPIRE_HAMMER_FEEDBACK=2` the same instrumented executable tracks two
sets during saturation.

- A **productive** clause is a direct premise of a search inference whose
  child reached the active set. A parent gets extra credit for a compact
  child and for reducing the weight. Its best such score counts.
- **Unresolved** clauses include active leaves without an observed activated
  child and clauses still waiting for activation. Short negative consequences
  receive extra weight. A bounded pool keeps 32 candidates and drops an entry
  when its clause is removed, selected from the passive set, or promoted to
  the productive ranking. Activating a waiting clause makes it a new active
  candidate. The pool samples the search frontier and can miss clauses.

The prover alternates rankings when sending worker results. A timeout can
combine evidence from several strategies, so a clause productive in one
worker may be unresolved in another. A model carries only the successful
worker's own sample. Lean sends the exact searchable symbol names in
`VAMPIRE_HAMMER_FEEDBACK_SYMBOLS` when the list fits in 32 KiB. For at most
256 such names the sampler groups clauses by their set of matching symbols
within each ranking. Lean always checks the tokens again.

```text
% VH_FEEDBACK 2
% VH_PRODUCTIVE 196 ~c3_goal(c0_x)
% VH_UNRESOLVED 279 ~c2_link(c0_x)
```

For each ranking, Lean takes the highest score per mapped constant and scales
the largest to 300. A missing ranking contributes zero. The *probe's* final
status determines the relative weights.

| Probe status | Productive | Unresolved | Reason |
| --- | ---: | ---: | --- |
| `Satisfiable` or `CounterSatisfiable` | 1 | 3 | Look for missing premises that discharge outstanding obligations. |
| `Timeout`, `GaveUp` or another inconclusive result | 1 | 1 | Search may have run out of time while making progress. |

These are heuristic weights. A retrieved theorem must still translate and
its proof must survive ordinary Lean checking.

## Inspect a run

Set `trace.vampire.premises` and `trace.vampire.routes` to see the matched
symbols, ranked theorems, accepted additions and proof replay. Set
`vampire.outputPath` to keep TPTP input and output. Probe filenames contain
`.feedback-`, so a retry cannot overwrite the probe. `FactReporting.usedFacts`
identifies the retrieved theorems actually present in a checked Lean proof.

For paired runs, keep the same initial facts and time limit, disable the
proof cache, and set both `vampire.parallel false` and
`vampire.portfolioCores 1` for single-core search. Use `VAMPIRE_TIMING_LOG`
to separate external prover time from export and replay. Measure the first
lookup separately to expose the cost of indexing a new import environment.
A gain on the example alone gives no estimate of the solve rate on Mathlib.

Each failed probe appends a `FEEDBACK` line to the timing log before any later
direct proof or retrieval. A tab separates the label from a JSON object with
`status`, `strategy` (`current` or `termination`), `protocol` (zero for a
missing block), `clues`, `keys`, `productive` and `unresolved`. The last two
counts are zero for the original strategy. For a paired comparison, group by
the control probe's status, report changes of probe status separately, and
count gains and losses from the final kernel-checked outcomes. A direct proof
or a successful first probe can produce no failed-probe event. Decomposed
goals can produce several.
