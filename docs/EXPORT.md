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
    L --> I[Instances: grounding, monomorphization, canonical instances]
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
  proofs before translation.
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

* **Grounding** (`Instances.groundUnrepresentable`): a premise with a binder
  the rank-1 IR cannot quantify over (a type family, a dependent instance) is
  instantiated where it matches the problem, at most 8 times.
* **Type families** (`Fibers.encode`): a goal over `β : α → Type` is rewritten
  over `PSigma β`.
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

Each IR fact is interpreted back into Lean and must be definitionally equal
to its source. If it isn't, the fact is reported as `dropped … during
export` and left out. If the negated goal is dropped, the route fails.

**Universes.** TPTP has none. A problem whose sorts span several universes
is exported universe-free (TF1, Vampire picks the instances), and also as a
ground variant (instances guessed by matching); both are searched.

## 5. Facts over the ground problem

The prover does not see definitional unfolding. Over the ground facts
(`alignedFacts`), the wide routes add:

* **Definition alignment** (`DefinitionAlignment`): expanded copies and defining
  equations of definitions unfolded in the goal or used on one side only.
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
