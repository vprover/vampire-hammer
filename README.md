# VampireHammer

VampireHammer is a Lean 4 tactic that uses Vampire to search for proofs and
reconstructs them in Lean. Every successful proof is checked by Lean's kernel.
It supports polymorphic first-order and higher-order problems.

## Installation

Use Lean 4.35.0 and add this to your `lakefile.lean`:

```lean
require vampire_hammer from git "https://github.com/vprover/vampire-hammer" @ "main"
```

If your project uses `lakefile.toml`, add this instead:

```toml
[[require]]
name = "vampire_hammer"
git = "https://github.com/vprover/vampire-hammer"
rev = "main"
```

Run `lake update` and `lake build`. Lake builds Vampire and the bundled TPTP
parser automatically using Git, CMake, and a C/C++ toolchain with C++20 support.
On macOS, install the Xcode Command Line Tools (`xcode-select --install`) and
use a Lean toolchain that matches your Mac's architecture.
The core library does not require mathlib or Duper. Pin a commit instead of
`main` for reproducible builds.

## Usage

```lean
import VampireHammer

example (p q : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : p a) : q a := by
  vampire [h₁, h₂]
```

Use `vampire [*]` or just `vampire` for all local hypotheses, and
`vampire only [h₁, h₂, lemma]` to restrict the tactic to the supplied facts,
without automatically added library lemmas, structure and typeclass laws,
constructor facts and Boolean facts. Per-call settings include
`(unfold := [f])`, `(defeq := [f])` and any option as `(name := value)`, for
example `(timeLimit := 20)` for `vampire.timeLimit`.

The tactic translates the problem into a rank-1 polymorphic IR and exports it
to TPTP (TF0, TF1, TH0 or TH1). The native rendering, a ground variant and the
first-order encoding of a higher-order problem are searched concurrently; the
first proof that replays is used. The default search allowance is 10 seconds
per attempt. Translation and reconstruction also use Lean's heartbeat budget.
See [tactic options](docs/TACTIC_OPTIONS.md) for configuration.

`vampire_export` logs the TPTP problems without searching. Set
`vampire.outputPath` to retain the input and prover output, or `trace.vampire`
for diagnostics. Set `vampire.executable` to use another certificate-emitting
Vampire build.

## Further information

- [Examples](Examples/) and [tests](Tests/).
- [Pipeline](docs/PIPELINE_OVERVIEW.md) and [module map](VampireHammer/README.md).
- [Premise export](docs/EXPORT.md) and [fixed-premise evaluation](Tests/testdata/fixed-premises/README.md).
- [Higher-order support](docs/HIGHER_ORDER_SCOPE.md).
- [IR design](docs/IR_DESIGN.md) and [dependencies](vendor/README.md).
- [Contributor notes](CONTRIBUTING.md).

# Generative AI statement

Large parts of lean reconstruction were generated with the help of AI tools such as (Claude Opus 5.5, GPT-6.1-Sol and GLM 5.3)
