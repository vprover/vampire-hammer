# VampireHammer

VampireHammer is a Lean 4 tactic that uses Vampire to search for proofs and
reconstructs them in Lean. Every successful proof is checked by Lean's kernel.
It supports polymorphic first-order and higher-order problems.

## Installation

Use Lean 4.37.1 and add this to your `lakefile.lean`:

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

Run `lake update` and `lake build`. For prebuilt binaries, replace `main`
with a [release tag](https://github.com/vprover/vampire-hammer/releases)
that provides archives for your platform and use the matching Lean toolchain.
Lake uses `curl` and `tar` to install the hammer, Vampire and the TPTP parser
when first building the dependency. If the archives are unavailable it
falls back to a source build. Use `lake --no-cache build` on a fresh checkout
to opt out of downloads.

Source builds require Git, CMake and a C/C++ toolchain with C++20 support.
On macOS, install the Xcode Command Line Tools (`xcode-select --install`) and
use a Lean toolchain that matches your Mac's architecture.

On Windows, use native Lean with a MinGW-w64 C compiler (`cc`) on
`PATH` for the parser. For the bundled prover, install Cygwin with
`cmake`, `make` and `gcc-g++`. Lake looks in `C:\cygwin64` by default.
For another location, set `VAMPIRE_CYGWIN_ROOT` to the installation
directory. Lake adds the Cygwin tools to the prover build's path only.

The core library does not require mathlib or Duper. Pin a commit instead of
`main` for reproducible builds.

## Usage

```lean
import VampireHammer

example (p q : α → Prop) (a : α) (h₁ : ∀ x, p x → q x) (h₂ : p a) : q a := by
  vampire [h₁, h₂]
```

Use `vampire [*]` or just `vampire` for all local hypotheses. Use
`vampire only [h₁, h₂, lemma]` to select the premises yourself. The export can
still use evidence carried by the data in those premises. For example, if
`codec` contains a proof that `codec.encode` is injective, `vampire only [h]`
can use `h : codec.encode a = codec.encode b` to prove `a = b`.
Per-call settings include
`(unfold := [f])`, `(defeq := [f])` and any option as `(name := value)`, for
example `(timeLimit := 20)` for `vampire.timeLimit`.

Use `vampire?` to find a proof and get a checked `vampire_replay`
suggestion. Accept it and commit the referenced `.tstp` files in
`vampire-proofs/` next to your Lean file. Re-elaboration reconstructs
the proof in Lean without running Vampire. See
[saving and replaying proofs](docs/TACTIC_OPTIONS.md#saving-and-replaying-proofs).

To finish a proof by hand, use `(leaveGoals := true)`. Here VampireHammer
proves the first conjunct from `hp` and leaves `Q` for the next tactic.

```lean
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  vampire only [hp] (leaveGoals := true)
  exact hq
```

This mode can also leave the empty case open when a proof needs an
inhabited type. By default, `vampire` fails if it cannot close the entire goal.
See [leaving goals open](docs/TACTIC_OPTIONS.md#leaving-goals-open) for details.

The tactic translates the problem into a rank-1 polymorphic IR and exports it
to TPTP (TF0, TF1, TH0 or TH1). By default the tactic searches available
renderings concurrently and uses the first proof that replays. Sequential
searches share the default 10-second solver allowance. Concurrent searches
can each use the remaining allowance. Translation and reconstruction use
Lean's heartbeat budget.
By default, the exporter plans unfolding across the goal and premises.
On the wide route, iterative discovery uses newly exposed operations to
specialize selected premises and revisit the unfolding plan. To restore
the previous settings, use `set_option vampire.unfoldMode "grind"` and
`set_option vampire.irIterativeDiscovery false`.
See [tactic options](docs/TACTIC_OPTIONS.md) for configuration.

When a focused export is expensive, the tactic can send Vampire a smaller
problem first. If Vampire finds a model, the tactic can retry with checked
instances of the selected premises or typing facts that connect dependent
binders. Enable `trace.vampire.routes` to see which input produced a proof.
See the [export guide](docs/EXPORT.md#routes).

`vampire_export` logs the TPTP problems without searching. Set
`vampire.outputPath` to retain the input and prover output, or `trace.vampire`
for diagnostics. Set `vampire.executable` to use another certificate-emitting
Vampire build.

`vampire` can reuse a checked proof when Lean re-elaborates a declaration.
See the [proof cache options](docs/TACTIC_OPTIONS.md#proof-cache) for where
entries are stored and how to run with a cold cache.

## Further information

- [Examples](Examples/) and [tests](Tests/).
- [Pipeline](docs/PIPELINE_OVERVIEW.md) and [module map](VampireHammer/README.md).
- [Premise export](docs/EXPORT.md) and [fixed-premise evaluation](Tests/testdata/fixed-premises/README.md).
- [Higher-order support](docs/HIGHER_ORDER_SCOPE.md).
- [IR design](docs/IR_DESIGN.md) and [dependencies](vendor/README.md).
- [Contributor notes](CONTRIBUTING.md).

# Generative AI statement

Large parts of lean reconstruction were generated with the help of AI tools such as (Claude Opus 5.5, GPT-6.1-Sol and GLM 5.3)
