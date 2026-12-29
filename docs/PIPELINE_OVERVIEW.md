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

A short focused search can precede the wide export. On the wide route,
[iterative discovery](EXPORT.md#5-facts-over-the-ground-problem) uses operations
exposed by definition alignment to specialize selected premises. Each new
fact carries a Lean proof.

With parallel search enabled and enough workers, the tactic races available
renderings and can also try splitting the goal (`GoalDecomposition`).
The first proof that replays wins. Sequential search shares a solver budget
across attempts and can reserve time for splitting after the main attempt
fails. For sorts whose inhabitation is unknown, the tactic can retry under a
nonemptiness assumption and prove the empty case separately (`EmptyDomains`).

Replay checks source facts and reconstructs derived nodes from their parents
with the inference handlers of `Backend`. A successful external search closes
the goal only when reconstruction and Lean kernel checking succeed.

See the [IR design](IR_DESIGN.md), the
[module map](../VampireHammer/README.md),
[reconstruction guide](RECONSTRUCTION_DESIGN.md) and
[option reference](TACTIC_OPTIONS.md).
