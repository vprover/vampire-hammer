# Proof pipeline

VampireHammer prepares a refutation goal from the selected premises. It first
tries a direct Lean proof; otherwise it translates the problem into a rank-1
polymorphic IR, exports it to TPTP, runs Vampire and replays the returned
proof in Lean.

```mermaid
flowchart LR
    Goal[Lean goal and premises] --> Prepare[Goal preparation and premise enrichment]
    Prepare --> Direct[Direct Lean proof]
    Prepare --> IR[Translation to the IR]
    IR --> Export[TF0 / TF1 / TH0 / TH1 and first-order encodings]
    Export --> Vampire[Vampire search]
    Vampire --> Decode[Proof decoding into the IR]
    Decode --> Replay[Local Lean refutation]
    Direct --> Kernel[Lean kernel]
    Replay --> Kernel
```

The renderings of a problem (the native one, a ground variant, and the
first-order encoding of a higher-order problem) are searched concurrently; the
first proof that replays is used and the other searches are cancelled. If the
search fails, the goal may be split (`GoalDecomposition`) or proved under the
assumption that a type is nonempty, with the empty case proved separately
(`EmptyDomains`).

Replay checks source facts and reconstructs derived nodes from their parents
with the inference handlers of `Backend`. A successful external search closes
the goal only when reconstruction and Lean kernel checking succeed.

See the [IR design](IR_DESIGN.md), the
[module map](../VampireHammer/README.md),
[reconstruction guide](RECONSTRUCTION_DESIGN.md) and
[option reference](TACTIC_OPTIONS.md).
