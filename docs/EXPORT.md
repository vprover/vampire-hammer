# What the export does

The export turns one `vampire` call into the TPTP problems Vampire searches:
the negated goal, the facts that may refute it, and the problem's own
generated facts. It runs between goal preparation and the search
(`IR/Frontend.lean`, `exportGoal`), and it keeps every piece that replay will
need to turn Vampire's proof back into a Lean proof.

This page describes the export end to end. The [IR design](IR_DESIGN.md)
has the details of each stage, and the [pipeline overview](PIPELINE_OVERVIEW.md)
shows where the export sits.

## The contract

Every fact that reaches Vampire has a Lean proof of a statement that is
definitionally equal to the exported formula:

* collected premises and hypotheses carry their own proofs;
* generated facts are proved when they are generated, mostly by `rfl`,
  `Iff.rfl`, a constructor, `noConfusion`, `casesOn` or a library lemma, and
  checked with `isDefEq` against their statements;
* reification is checked by interpreting each IR fact back into Lean and
  comparing it with the source statement (the faithfulness check). A fact
  that fails it is **dropped**, never sent changed.

The export can therefore add or drop facts freely without affecting
soundness. Its only risk is missing information: a problem that lacks a fact
the proof needs ends in `Satisfiable` (saturation) or in a `Timeout`.

## Overview

```mermaid
flowchart TD
    G[Negated goal and local hypotheses] --> C[Premise collection]
    C --> E[Enrichment]
    E --> L[Generated laws]
    L --> D[Guarded domains and indexed constructor facts]
    D --> I[Instances: grounding, monomorphization, canonical instances]
    I --> T[Translation to the IR and faithfulness check]
    T --> U[Universes: universe-free TF1 or ground]
    U --> A[Facts over the ground problem]
    A --> T2[Translation again, one signature]
    T2 --> R[Rendering: TF0, TF1, TH0, TH1, encodings]
    R --> V[Vampire]
```

One call exports the goal several times, as **routes** (below). Each route
runs the stages with different settings.

## 1. Collecting the facts

`goalSources` gathers the facts of the refutation.

* **Base collection** (`Premise.collect`): the negated goal, the hypotheses
  that goal preparation introduced, the local hypotheses (`*`), the explicit
  hints (`vampire [h₁, h₂]`), the equations of `defeq` definitions, and the
  definitions in `unfold`, unfolded everywhere. Every statement is
  normalized by reducible unfolding, with class operations kept folded so
  that `<` at `ℕ` still meets a polymorphic lemma's `<`.
* **Bridge lemmas** (`Export/BridgeLemmas`): hints whose conclusion matches the
  goal (or a side of it), with their hypotheses discharged by selected Lean
  proofs before translation. A selected premise can discharge a ground
  hypothesis once its remaining typeclass arguments are synthesized.
* **Enrichment** (`Export.Internal.enrichFacts`): structure and typeclass laws,
  attribute, sibling and suggested lemmas, data witnesses, instance and
  projection definitions, constructor facts, law instances, coercion facts,
  `Bool` and `decide` facts, and definition alignment. The benchmark switches
  off the suggested and sibling lemmas, so only the theorem's own premises
  and generated facts take part there.

## 2. Generated laws

The export adds facts that the prover would otherwise have to rediscover from
definitions it cannot see. All are about what the problem already mentions.

| Facts | Source | Example |
| --- | --- | --- |
| Structure laws | `Structures.structureLaws` | `(Prod.mk p.1 p.2) = p`, `(a, b).1 = a` |
| Introduction laws | `Structures.introLaws` | `AddHomClass … → ZeroHomClass … → AddMonoidHomClass …` |
| Datatype laws (recursive types) | `Datatypes.laws` | induction, distinctness, injectivity; seen only by Vampire's datatype rules |
| Sum facts (non-recursive types) | `Datatypes.sumFacts` | `x = none ∨ ∃ a, x = some a`, `some a = some b → a = b`, `none ≠ some a` |
| Case equations | `Structures.constructorEquations` | `true && y = y`, `false && y = false` |
| Numeral facts | `Structures.numeralFacts` | `(0 : ℕ) ≠ 2`, `0 < 2` |
| Motive instances | `Instances.motiveInstances` | `abs_by_cases` with `P := fun y => y * y = a * a` |
| Set laws | `Structures.setLaws` | `Set.ext`, `a ∈ {x | p x} ↔ p a` |
| Nonempty laws | `Structures.nonemptyLaws` | `¬ IsEmpty α` from a `Nonempty α` |

Sum facts cover types with 2 to 16 constructors, at most 4 types per
problem. Recursive datatypes are capped at 8 constructors, since they become
Vampire `datatype` declarations.

## 3. Instances

Lean writes one operation through many instance paths: a lemma's `a + b` is
`hAdd (instHAdd (toAdd inst)) a b`, a goal's on `ℕ` is
`hAdd (instHAdd instAddNat) x y`. Unless these become one symbol, the lemma
never applies. Before translation:

* **Indexed domains** (`vampire.irGuardedCarriers`): the wide route rewrites
  supported indexed binders before grounding. `Fin n` uses `Nat` with the guard
  `k < n`. Local families, indexed inductives and `Vector` can use a packed
  carrier with one padding point. Only values from the requested fiber pass the
  guard. Universal binders put it in an implication and existential binders
  put it in a conjunction. Lifted predicates share the carrier representation,
  including binary relations over independently indexed packed fibers.
  Generated closure facts certify the membership of observed packed terms and
  of supported unary operations on valid inputs. Every rewrite and closure fact
  carries a Lean proof for replay. Goal-local families already represented
  by Sigma, PSigma, or dependent sections use their corresponding bridges.
  Fixed-index `Fin` comparisons retain their native form. Checked
  call-site bridges align partially applied comparisons with natural-number
  order, and projecting standard casts or literals preserves their modular
  value. When a negated finite equivalence reduces to two definitionally
  equal propositions, the exporter uses the same spelling for both sides.
  This includes equivalences whose predicates accept a proof of the bound.
* **Subtype data equality** (`vampire.projectionDefinitions`): on the wide
  route, when a side of the negated goal computes under the data projection, the exporter
  rewrites the subtype equality to its data equality with a checked
  extensionality proof. The pass is limited to 192 Lean heartbeats or half
  of the remaining elaboration allowance, whichever is smaller.
* **Indexed constructor inversion** (`vampire.irIndexedInversion`): at an
  observed indexed inductive type, the exporter checks which constructor
  branches cover the fiber. A Lean case split certifies the exported
  exhaustiveness fact. This can supply empty-fiber facts, singleton
  equalities, and concrete constructor witnesses to replay.
* **Packed equality** (`Datatypes.packedEqualityFacts`): observed Sigma and
  PSigma equalities get checked congruence facts when their constructor
  payloads are compared heterogeneously or their dependent projections
  have a common carrier.
* **Grounding** (`Instances.groundUnrepresentable`): a premise with a binder
  outside the rank-1 IR, such as a dependent instance, is instantiated where
  it matches the problem. The worklist mode revisits premises when a new
  relevant application appears. The original two passes and a repeated
  two-pass baseline remain available as `current` and `extra`.
* **Type families** (`Fibers.encode`): a goal over `β : α → Type` is rewritten
  over `PSigma β`. When a problem already uses `Sigma β`, paired
  quantifiers and their predicates reuse that carrier. With
  `vampire.irGuardedSections`, dependent functions use sections of the
  packed family, guarded by pointwise index equalities. Supported
  predicates on those functions can use the same representation.
* **Type binders first** (`Instances.hoistTypeBinders`), so that they become type
  parameters. Instance binders over those types only (`[Preorder α]` after
  `a b : α`) move up with them, so that monomorphization, which only looks
  at the leading type and instance binders, sees them too.
* **Monomorphization** (`irInstanceMode "monomorphize"`, the alternative route; `Instances.monomorphize`): each polymorphic
  fact is instantiated at the instance prefixes it matches (at most 8), and
  a ground instance prefix becomes one symbol (`c0_hAdd`).
* **Canonical instances** (`Instances.canonicalize`): closed instance terms
  that are equal at instance transparency become the first one met.

The **equations** mode (`irInstanceMode "equations"`, the default) keeps
facts polymorphic and exports the equations between their instance terms and
the problem's instead. The other mode is searched as the *alternative route*
below (`vampire.irAlternativeAttempt`).

The guarded carrier pass abstracts one final term index. Earlier arguments
stay fixed, and a lifted operation's output index must be independent of its
fiber argument. Proof-producing rewrites cover supported occurrences.
Unresolved dependent expressions still use the existing translation and
fallback routes.

Using predicates to restrict quantification to the values of an encoded type
has precedents in dependent-type hammer translations and rank-1 type-guard
encodings. [Czajka and Kaliszyk, *Hammer for Coq*](https://link.springer.com/article/10.1007/s10817-018-9458-4), [Blanchette et al., *Encoding Monomorphic and Polymorphic Types*](https://arxiv.org/abs/1609.08916).

For higher-order proving, partial equivalence relations support a
translation from dependently typed HOL to HOL. Here the section rewrite
uses pointwise index equality for an observed Lean family.
[Rothgang, Rabe, and Benzmüller, *Theorem Proving in Dependently-Typed Higher-Order Logic*](https://arxiv.org/abs/2305.15382).

The export pipeline uses composable, proof-producing transformations in the
spirit of work on preprocessing for dependent type theory. Its guarantee
applies to the supported patterns above. Lean checks the transformed facts
and the replayed proof for each successful query. [Blot et al., *Compositional Pre-processing for Automated Reasoning in Dependent Type Theory*](https://doi.org/10.1145/3573105.3575676).

To compare grounding modes and feature ablations on the same explicit
premises, build the library and run the fixed-premise evaluation.

```sh
lake build
python3 Tests/evaluate-premises.py \
  Tests/testdata/fixed-premises/Worklist.lean \
  Tests/testdata/fixed-premises/Carriers.lean \
  Tests/testdata/fixed-premises/Sections.lean
```

The evaluator records one JSONL row per configuration. Use
`--mode worklist --no-ablations` for a single configuration per file.
The [evaluation guide](../Tests/testdata/fixed-premises/README.md) shows how
to rerun held-out Mathlib declarations and proof-derived diagnostics.

### Follow-up export diagnostics

These interventions were supplied manually in fixed-premise Lean/Vampire
experiments. They identify candidates for automatic preprocessing.

* **Expose the list read and preserve Fin eta.** For
  `List.Vector.get_replicate`, giving Lean the index bound and changing the
  goal to a list read let `List.getElem_replicate` replay. For
  `List.Vector.get_set_of_ne`, the projected form alone still failed.
  Adding checked `(⟨i.val, i.isLt⟩ : Fin n) = i` and the matching equation
  for `j` closed the proof. [Guarded carrier and projection code](../VampireHammer/IR/GuardedCarriers.lean)
* **Substitute one selected constructor witness.** For
  `List.Vector.tail_map`, opening `Vector.exists_eq_cons v` and rewriting
  by its equality let the generic `map_cons` and `tail_cons` facts replay.
  Leaving the equality as an assertion still failed, even with those
  equations specialized to the witness. [Witness collection](../VampireHammer/Export/DataWitnesses.lean)
* **Lift checked equalities through observed proposition contexts.** For
  `Set.Finite.pi'`, a checked equality between `Set.pi univ t` and the
  comprehension still failed alongside `Set.Finite.pi ht`. Exporting
  `Iff.of_eq (congrArg Set.Finite align)` with that same applied premise
  replayed. A reflexive `Iff` control timed out. With the generic
  `Set.Finite.pi` premise, replay still failed at prenexing unless the
  experiment supplied `Nonempty` for the index type.
  [Definition alignment](../VampireHammer/Export/DefinitionAlignment.lean)
* **Apply extensionality or injectivity before export.** Preapplying
  `DFunLike.coe_injective` recovered `DFinsupp.subtypeDomain_sub`.
  Applying `DMatrix.ext` exposed pointwise goals for both empty-index
  subsingleton theorems, where the corresponding `IsEmpty.false` fact
  closed each branch. The automatic decomposition control still missed the
  left-index case. Matrices on two unit indices with Boolean entries
  provide a counterexample without an empty index.
  [Goal decomposition](../VampireHammer/GoalDecomposition.lean)
* **Pair ordinary and heterogeneous projection congruence.** A
  `DFinsupp.mk'.inj`-shaped query replayed with the selected constructor
  equality and two conditional projection facts, one for equality of the
  functions and one for `HEq` of the dependent supports. Either projection
  alone failed. The historical benchmark row omitted its inaccessible
  equality hypothesis. [Packed equality facts](../VampireHammer/IR/Datatypes.lean)
  For a general proof-producing congruence procedure on functions with
  dependent arguments, see [Selsam and de Moura, *Congruence Closure in Intensional Type Theory*](https://arxiv.org/abs/1701.04391).

## 4. Translation to the IR

`translate` reifies each fact into the polymorphic IR (rank-1 types,
`Prop`-valued built-ins, `∀`/`∃` over λ):

* constants with type parameters stay polymorphic symbols, and instance
  arguments become ordinary arguments;
* anything else (a dependent application, a proof, a stuck match) becomes an
  **atom**: abstracted over the variables it mentions and declared as a
  constant whose meaning is that Lean term. An atom that is an instance of an
  existing atom family is that family applied, so `(a, b) ∈ R` of a
  hypothesis and `fun b => (a, b) ∈ R` of a lemma meet. Facts with binders
  (λs, dependent `∀`) are therefore translated first; if that order drops
  facts that the given order would keep, the given order is used;
* sets stay an opaque sort `Set α` with a membership predicate (unless
  `vampire.irSetsAsPredicates`).

A bounded definitional equality check can canonicalize the sides of the
negated goal's equality. If Lean confirms the sides agree, Vampire sees a
reflexive equality and replay retains the original negated goal proof.

Each IR fact is interpreted back into Lean and must be definitionally equal
to its source. If it isn't, the fact is reported as `dropped … during
export` and left out. If the negated goal is dropped, the route fails.

**Universes.** TPTP has none. A problem whose sorts span several universes
is exported universe-free (TF1, Vampire picks the instances), and also as a
ground variant (instances guessed by matching); both are searched.

After a mixed-universe polymorphic refutation, `vampire.irProofDirectedGrounding`
uses the proof's type occurrences to ground its cited input facts. The
smaller problem keeps the goal and datatype support and must yield its own
refutation that replays in Lean. This attempt requires at least a 25%
reduction in input facts and uses at most one second or one fifth of the
remaining search budget, whichever is smaller. The full grounded input
is used when the shorter attempt fails or the first proof uses choice
over an input symbol with an implicit definition.

With `vampire.irProofDirectedGrounding` enabled, a validated same-universe
TF1 certificate can also trigger a ground retry when replay reports that
it has no `Nonempty` instance or local value for a sort. Each polymorphic
fact in the retry must have exactly one type parameter. The retry checks
at most six observed closed type constructors with no arguments, looking
for a single type with a synthesizable Lean `Inhabited` instance that can
instantiate all those facts. The export has a 2,000-heartbeat allowance,
capped to half of the remaining elaboration allowance. A TF0
rendering gets a fresh search of at most one second or one fifth of the
remaining allowance, whichever is smaller, and at least 100 milliseconds
must remain in that slice. Lean checks the new proof independently. If
the retry fails, the tactic reports the original replay error.

## 5. Facts over the ground problem

The prover does not see definitional unfolding. Over the ground facts
(`alignedFacts`), the wide routes add:

* **Definition alignment** (`DefinitionAlignment`): expanded copies and defining
  equations of definitions unfolded in the goal or used on one side only.
  The `vampire.definitionalInverses` switch also controls checked inverse
  equations for observed unary functions and injectivity facts for eligible
  constructor projections. [Diagnosing definition alignment](TACTIC_OPTIONS.md#diagnosing-definition-alignment)
* **Coercion facts** (`CoercionNormalization`): copies of facts with their
  coercions in `simp` normal form, and for each bundled coercion its
  extensionality and injectivity. An equation between bundled values
  (`mker f = prod ⊥ ⊤`, `f = g` of monoid homs) gets them even when no
  coercion is written.
* **Instance unfoldings** (`Instances.instanceUnfoldings`): one step of a class
  operation at a concrete instance, `(f ⊔ g) x = f x ⊔ g x`.
* **Membership unfoldings** (`Instances.membershipUnfoldings`): what membership
  in a set operation means, `x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t`. Their subjects are
  * the sets of every `x ∈ op ā` written in the facts, also behind an
    abbreviation (`SetRel α β := Set (α × β)`);
  * every set-valued or `SetLike`-valued term (a subgroup, a submodule) in
    the facts, even where no membership is written: for
    `mker (fst M N) = prod ⊥ ⊤` they give `x ∈ mker f ↔ f x = 0`,
    `x ∈ prod s t ↔ x.1 ∈ s ∧ x.2 ∈ t`, `x ∈ ⊥ ↔ x = 0`, `x ∈ ⊤ ↔ True`;
  * a coerced substructure, `x ∈ ↑p ↔ x ∈ p`.

  The explicit arguments are generalized. When the unfolding applies a
  closed bundled map, the closed occurrence is also exported with that map
  reduced (`x ∈ mker (fst M N) ↔ x.1 = 0`). Unfolding stops at a membership
  of another kind (`Multiset`, `Finset`), so that it never opens a
  quotient.
* **Definition equations** (`Instances.definitionEquations`, option
  `vampire.irDefinitionEquations`): for small non-recursive definitions
  applied in all of the facts above, `∀ ā, c ā = unfolded`, proved by `rfl`:
  `∀ x, id x = x` where the alignment exposes `Equiv.refl α x` as `id x`.
  Excluded are connectives the IR has built in (`ite`, `¬`, `≠`),
  instances, projections, class operations, matchers and recursors, unfoldings that are λs, wrappers of an argument
  (`Set.ofPred p`), and structures of functions or proofs. A definition the
  negated goal uses only gets its closed occurrences. At most 16.

* **Equation closure** (`Instances.equationClosure`, option
  `vampire.irEquationClosure`): Lean's equation lemmas (`getEqnsFor?`) of
  every definition all of the facts above apply, at the occurrence's type
  and instance arguments: `(Int.ofNat n).neg = Int.negOfNat n`,
  `(a :: as).head! = a`, `x.add b.succ = (x.add b).succ`. This includes
  definitions by `match` and recursive ones. A class operation at a
  concrete instance gets the step into its implementation when that has
  equations (`-x = Int.neg x` at `ℤ`, `a + b = Nat.add a b`). The
  definitions the equations introduce follow, for up to 3 rounds. Then the
  closed values of inductive types in all of these get their constructor
  form (`-1 = Int.negSucc 0`, `2 = Nat.succ 1` when `Nat.succ` occurs), so
  that equations on constructors apply. Equations whose sides are typed
  through different spellings of a type (`Multiset.ofList = Quot.mk _`),
  that end in a `panic`, or that build structures of functions or proofs
  are left out. At most 128.

The problem is then translated again with these facts, so that all share one
signature.

## 6. Rendering

`renderProblem` picks the most restrictive dialect that can express the
problem: TF0, TF1, TH0, then TH1.

* First-order dialects use FOOL (`$o` as data, `$ite`).
* In THF, conditionals become an axiomatized constant `ite`.
* Recursive datatypes become Vampire `datatype` declarations (an extension of
  TPTP that needs the pinned Vampire), with structural induction switched on.
* A problem that only TH0/TH1 can express is also encoded into first-order
  logic (`IR/Encoding.lean`: `Arrow`/`Pred` sorts, `app`, lifted λs,
  extensionality).

`Output` keeps the table from every emitted name back to the IR, which the
proof decoder uses.

## Routes

One call exports the goal in several ways (`refuteMainGoal`). All draw from
one search clock (10 s in the benchmark).

| Route | What it exports | Budget |
| --- | --- | --- |
| Focused | the collected facts and the hints' bridge lemmas only, no generated laws or ground facts; duplicate and reflexive facts pruned | at most 1 s |
| Wide | everything above, in each rendering: native, ground variant, first-order encoding | the rest |
| Alternative | the wide export in the other instance mode (`monomorphize` by default) | raced in parallel, or a share of the clock after the wide route in sequential mode |
| Routed slices | the sequential schedule of the wide renderings: higher-order first, then first-order, then higher-order with another strategy | fixed shares of the clock |

If every route fails, the goal may be retried:

* with `Nonempty` assumptions for sorts without inhabitants
  (`EmptyDomains`), the empty case proved separately;
* split by its constructors or an `@[ext]` lemma (goal decomposition); each
  branch is exported again.

A `Satisfiable` or `CounterSatisfiable` verdict also answers later attempts
with byte-identical TPTP and the same solver options for that goal. Timeouts
and incomplete searches remain eligible for another attempt. The
higher-order abstraction retry forces its extensionality mode inside
Vampire's portfolio workers. An explicit `--func_ext` in
`vampire.irOptions` takes precedence. If a portfolio worker explicitly
reports it could not write its result and Vampire returned no verdict, the
tactic spends the remaining search allowance on a single-process recovery.

## Reading a trace

With `set_option trace.vampire true` and `set_option trace.vampire.routes true`:

| Trace line | Meaning |
| --- | --- |
| `focused route/tf0 received 3 assertions: […]` | the facts that reached Vampire on that route |
| `… dropped X during export: …` | a fact failed translation or the faithfulness check |
| `dropped alignment fact X: …` | a generated ground fact failed translation |
| `N definition alignment and coercion facts, N instance unfoldings, N membership unfoldings, N definition equations` | the ground facts of a wide export |
| `IR sum facts: […]`, `IR datatype laws: […]`, `IR structure laws: […]` | the generated laws |
| `IR monomorphization: X: 0 instance(s)` | a polymorphic premise met nothing in the problem |
| `exported h as f1 with opaque terms […]` | a hypothesis went through atoms |

`set_option vampire.outputPath "/path/prefix"` saves every TPTP problem and
Vampire's output next to it (`prefix.tf0-NNNN.p` and `.p.out`).

A `Satisfiable` result means the exported problem has a model, so it lacks
something the proof needs. Typical causes: a dropped fact, two spellings of
one operation as different symbols, a definitional unfolding that no
generated fact states, or a premise with no instance.
