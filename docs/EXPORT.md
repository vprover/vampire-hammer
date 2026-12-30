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
    P[Selected statements and goal] --> U0[Unfolding plan and binder introduction]
    U0 --> C[Premise collection]
    C --> E[Enrichment]
    E --> S[Apply the plan to the selected sources]
    S --> L[Generated laws]
    L --> D[Guarded domains and indexed constructor facts]
    D --> I[Instances: grounding, monomorphization, canonical instances]
    I --> T[Translation to the IR and faithfulness check]
    T --> U[Universes: universe-free TF1 or ground]
    U --> A[Extend the plan with ground facts]
    A --> T2[Check new facts against the existing signature]
    T2 --> R[Rendering: TF0, TF1, TH0, TH1, encodings]
    R --> V[Vampire]
```

One call exports the goal several times, as **routes** (below). Each route
runs the stages with different settings.

The optional [clause feedback experiment](CLAUSE_FEEDBACK.md) can extend a
checked wide export after a short Vampire search. It is disabled by default
and for all `vampire only` calls.

## 1. Collecting the facts

Goal preparation and `plannedSources` share an
[unfolding plan](../VampireHammer/UnfoldingPlan/Sources.lean). The plan
records which definitions were opened to introduce binders and which
predicates the supplied theorems already use. It also checks the implications
exposed by unfolding their conclusions. If an implication concludes the
goal's comparison of the same operator, preparation can stop there. A
generic reflexivity lemma alone leaves the binders available, including
binders whose type could be empty.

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
  `Bool` facts and `decide` facts. The 10k benchmark
  disables suggested and sibling lemmas. The wide route can still collect
  matching attribute and rewrite lemmas.
* **Source unfolding** (`UnfoldingPlan.Plan.sources`) runs after collection
  on every route, including `vampire only`. In `grind` mode it keeps the
  source predicates and supplies checked applications and copies for
  properties opened during introduction. In the default `plan` mode it applies the
  problem-wide selection to all the collected statements. Each expansion
  uses a proof from the current collection. A statement inspected during
  preparation cannot supply a missing proof.

A focused search can finish before the first lookup in Lean's imported
rewrite index. A wide search builds the index on first use. When goal
decomposition runs exports in parallel, the tactic prepares the index on the
calling thread before starting workers that may query it. This also works
with a single Lean elaboration thread (`-j 1`).

An explicit premise may need a bundled value that its conclusion does not
determine. For example, a hint may supply a record with a field
`decode : B → A`, and the local context may contain `b : B`. The exporter
can apply the premise to `record.decode b`. It tries up to four functions
from a record, starting with its coercion and then eligible direct data
fields. The inverse map of an equivalence is one instance. Each application is
type-checked with its own metavariables under the shared data-witness
budget. [Data witnesses](../VampireHammer/Export/DataWitnesses.lean)

For a goal `P (fun x => g (f x))`, selected lemmas may already establish
`P f` and `P g`. If `P` takes a map as its single explicit argument and
unfolds to a universally quantified proposition, goal preparation exposes
that proposition for the composition and each stage. For injectivity, the
result includes `∀ x y, g x = g y → x = y`. For surjectivity, it includes
`∀ y, ∃ x, g x = y`. Vampire must connect the equalities or the witnesses
to prove the goal. The same rule handles user-defined properties, partially
applied functions and repeated stages.

The pass looks for evidence among named hints and local hypotheses selected
by `*`. It considers at most 16 candidates and needs a matching proof for
every distinct stage. Other hint terms still go through ordinary premise
collection. A missing stage leaves the original search available. This
preparation follows `vampire.exposeGoalBinders`.
[Composition export](../VampireHammer/Export/CompositionLaws.lean)

An explicit structure value can also supply a witness for proof replay.
If `pointOf s` has a data field of type `↥s`, passing
`vampire only [h, pointOf s]` makes that field available when replay
needs an element of `↥s`. The structure remains available for ordinary
data-hint instantiation. [Premise collection](../VampireHammer/Premise.lean)

With `vampire only [*] (projectLocalInstances := true)`, the wide export
can also use proof fields carried by the selected local instances. For
example, `[AddGroup α]` supplies the cancellation and identity laws needed
to reason about a homomorphism. Lean checks the projections, including
inherited fields. This option takes at most 32 fields from instance binders
and skips ordinary structure values. It leaves library premise selection
and `vampire.objectLaws` disabled in restricted calls. Omitting `*` or
leaving the option at its default of `false` keeps these fields out.

`vampire only [*] (projectLocalStructures := true)` does the same for
ordinary record arguments. For example, a lower adjoint `l` carries a
proof that `l x ≤ y ↔ x ≤ u y`. Its field type is a named predicate.
Exposing the universal quantifiers lets Vampire use it directly, with
the original projection as evidence. This option skips instance binders,
local definitions, proof hypotheses and implementation details. An
ordinary argument of class type is a record argument.

The two options are independent and both default to `false`. Each can
project up to 32 proof fields with a shared budget of 1,200 heartbeats
per option. For a lower adjoint on ordered types, both the Galois
connection and the order laws can matter. To make both available, use

```lean
vampire only [*] (projectLocalStructures := true) (projectLocalInstances := true)
```

The wide export checks these projections without retrieving library
theorems. Both options require the wildcard in a restricted call.
[Record field tests](../Tests/Frontend/SelectedRecordFieldTests.lean)

With the experimental `vampire.objectLaws` option, dependent binders in
a projected law can be matched against the types of local declarations.
For a law about consecutive arrows, local values `f : Hom a b` and
`g : Hom b c` supply one consistent assignment of the three endpoints.
The same rule applies to other families and arities. Fixed parameters and
repeated indices must agree across the whole match. Search starts with the
binder that has the fewest local candidates and shares a heartbeat budget
across laws. The exporter keeps the quantified law and adds at most three
specialized copies per law and twelve per collection.
[Local structure laws](../VampireHammer/Export/Premises.lean)

The unfolding plan matches a requested definition by its exact name. When
a class operation delegates to another projection, it tracks the projection
that supplied the inline field. This lets a request for that projection
reach the implementation through the outer operation. An applied predicate
wrapper such as `Set.ofPred p x` reduces to `p x` when its definition
forwards the predicate unchanged and Lean verifies the reduction. The rule
requires an argument for the predicate so that a bare `Set.ofPred p` can
retain its opaque set type. [Unfolding plan](../VampireHammer/UnfoldingPlan.lean)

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
  `k < n`. Local families, indexed inductives and nonrecursive structures such as
  `Vector α n` can use a packed carrier with one padding point. For a
  structure the final data parameter must occur in a constructor field's
  type. A proof field such as `items.size = n` qualifies. An unused
  parameter, an element type, or a class dictionary stays on the ordinary
  translation path. Only values from the requested fiber pass the
  guard. Universal binders put it in an implication and existential binders
  put it in a conjunction. Lifted predicates share the carrier representation,
  including binary relations over independently indexed packed fibers.
  Generated closure facts certify the membership of observed packed terms and
  of supported unary operations on valid inputs. Every rewrite and closure fact
  carries a Lean proof for replay. Goal-local families already represented
  by Sigma, PSigma, or dependent sections use their corresponding bridges.
  Fixed-index `Fin` comparisons retain their native form. The exporter
  connects observed standard comparisons to natural-number order, including
  `a ≤ b` when both operands are local values of `Fin n`. Lean checks the
  ordering instance before adding the equivalence. A custom reversed order
  stays distinct. Projecting standard casts or literals preserves their modular
  value. When a negated finite equivalence reduces to two definitionally
  equal propositions, the exporter uses the same spelling for both sides.
  This includes equivalences whose predicates accept a proof of the bound.
* **Subtype predicates** (`vampire.irGuardedCarriers`) apply on both focused
  and wide exports. For each observed subtype projection with a concrete
  or local argument, Lean supplies `Subtype.property`. The exporter keeps
  the original predicate for matching membership lemmas and adds its
  reduced form when distinct. For instance, membership in the complement
  of a singleton exposes a disequality.
* **Subtype data equality** (`vampire.projectionDefinitions`): on the wide
  route, when a side of the negated goal computes under the data projection, the exporter
  rewrites the subtype equality to its data equality with a checked
  extensionality proof. The pass is limited to 192 Lean heartbeats or half
  of the remaining elaboration allowance, whichever is smaller.
  A wide export can also expose an operation on either side of a data
  equality. If unfolding a call computes a subtype projection and the
  resulting operation occurs in a selected premise, Lean checks the
  defining equation at that call. The exporter appends the equation to
  the original assertions. This connects a vector read to the list read
  used by a selected lemma, including its dependent index.
  [Regression](../Tests/Frontend/SubtypeOperationTests.lean)
* **Indexed predicate introduction.** For a nonrecursive predicate with at
  most four constructors, the exporter matches each constructor against
  observed goal indices. If the indices determine all data arguments, the
  remaining proof obligations become antecedents. For example, the left
  constructor of `Prod.Lex r s x x` gives
  `r x.1 x.1 → Prod.Lex r s x x`. Lean checks the constructor application.
  When a class projection reduces to an indexed predicate, the exporter
  keeps the projection in the conclusion. For example, on a sum with
  componentwise order, `Sum.LiftRel.inr` supplies the implication
  `x ≤ y → Sum.inr x ≤ Sum.inr y`, using the same `≤` symbols as the goal.
  The exporter adds at most eight such rules and needs no library theorem
  characterizing the relation. [Tests](../Tests/IR/RelationIntroTests.lean)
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
  relevant application appears. The matcher indexes shared expression
  subterms once per collection and retains the order of the first matching
  occurrences. A premise with no type binders to assign can skip the search
  for candidate types. The original two passes and a repeated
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
  a ground instance prefix becomes one symbol (`c0_hAdd`). Matching
  first considers the original inputs. A specialized equation can reveal
  an operation at a new type. For example, a rule about `f` can expose
  `g` at the same type, making a rule about `g` applicable even when it
  came first. Up to two further passes revisit unmatched collected
  premises, sharing 800 heartbeats. Each pass uses the instances from
  completed passes and preserves the original premise order. Unmatched
  rules stay polymorphic.
  [Instance matching tests](../Tests/IR/ChainedInstanceTests.lean)
* **Canonical instances** (`Instances.canonicalize`): closed instance terms
  that are equal at instance transparency become the first one met.
  A bounded check also recognizes transport along type synonyms. Candidates
  are grouped by class and each export caches the representative of each
  instance term.

The **equations** mode (`irInstanceMode "equations"`, the default) keeps
facts polymorphic and exports the equations between their instance terms and
the problem's instead. Its alternative route uses monomorphization.

Use `vampire only (irInstanceMode := "specialize") [add_comm]` to keep
the general theorem and include a checked copy for an observed addition.
The focused export tries a small problem first. It replaces directly
matched premises with their instances and treats closed operations as
symbols. It skips generated laws and does not revisit matches. The wide
export keeps the general premises and their operation symbols, reusing
matches found while generating the instance equations. Each pass takes
at most two copies per selected premise and twelve in total. The alternative
uses plain equations, so no route requests full instance monomorphization. Set `irAlternativeAttempt := false` to test the primary
route alone. Independent grounding for dependent binders and universe
constraints still applies.

The unfolding plan also examines selected local hypotheses such as
`h : MyProperty`. If one eligible definition step exposes universal binders,
the exporter can supply the expanded implication alongside the original.
The usual rule count and expression growth limits apply.

With the default plan and definition alignment, the root goal also gets
a shared 1,500-heartbeat check when both `unfold` and `defeq` are empty.
For an equality headed on either side by a recursive definition from
the current module, equation closure can supply up to eight defining
equations. Otherwise the plan can open one small wrapper when a selected
rule mentions the operation it hides. This covers membership on both
sides of an equivalence in the same preimage, and an equality in a
disjunction whose conditional branches use the same operation. A rule
that already mentions the wrapper separately prevents this expansion.
The route trace reports the inferred name.

Before search, the equations route can recover a selected lemma that
failed IR translation. It matches just the rejected premises against the
checked goal and up to 24 accepted axioms. A lemma without a matching
instance argument can use the observed type arguments of the same
operation. For example, `f (g 0)` can supply `Nat` for a rejected rule
about `f` while an accepted rule about `g` stays polymorphic.

This step shares a 1,600-heartbeat budget and adds at most eight
proof-carrying instances, with at most two matches per premise. It
preserves the original signature entries, goal and rejection diagnostics.
A trace under `trace.vampire.routes` lists the added facts. A rejection
of the goal itself still fails the export. The normal alternative route
remains available if search on the mixed problem fails.
[Selective specialization tests](../Tests/IR/SelectiveSpecializationTests.lean)

Equal applications may use different dictionaries. For example, the zero
and one of `AddChar A M` represent the same character, but `OfNat _ 0`
and `OfNat _ 1` have different indices. Each dictionary equation requires
definitional equality of both the types and the terms.
[Tests](../Tests/IR/InstanceEquationTests.lean)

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

### When the second bound type depends on the first value

Consider two selected facts `∀ x y, P x y` and `∀ x y, P x y → Q x y`,
where `x : B i` and `y : C (k x)`. With no values of either type in the
goal, grounding has no concrete pair to try. With
`vampire.irDependentTypingGuards`, Vampire can reason about the two
quantified rules over packed carriers. A pair is valid when the first
value has index `i` and the second has the index obtained by applying
`k` to that first value. Both rules use the same validity predicate and
the same interpretations of `P` and `Q`. An actual pair `a : B i`,
`b : C (k a)` has a Lean proof of validity. An empty fiber contributes
no such witness.

The pass recognizes adjacent universal binders in selected facts and
matches them with an observed predicate application or an existential pair
in the goal. It preserves negation, conjunction, disjunction and implication
between the supported binary predicates. Lean proves the quantifier
equivalences and the connections to observed applications. Targeted
refinement keeps its original negated goal and appends the checked guarded
consequence. The wide route can use the guarded goal directly and also
tries to retain its original form as a checked fact.
[Encoding](../VampireHammer/IR/DependentTypingGuards.lean) ·
[Proof and empty-fiber regressions](../Tests/IR/DependentTypingGuardTests.lean)

CoqHammer carries the context of earlier binders into the guard for a later
dependent type. Its first-order translator can express type membership with
a predicate. Here the two indices determine a concrete Lean proposition for
the guard, so the exporter can supply its proof at every observed pair.
[Czajka and Kaliszyk, *Hammer for Coq*](https://link.springer.com/article/10.1007/s10817-018-9458-4) ·
[CoqHammer implementation](https://github.com/lukaszcz/coqhammer/blob/ba29cd02abd5395cb223b2c474f581ecd90f5af1/src/plugin/coq_transl.ml#L2588-L2664)

### Values that require a proof argument

A selected fact can have the form `∀ h : P, R (pick h)`, where `pick h`
has a type independent of `h`. When the goal uses the relation and leaves
the choice of value open, the focused route can export `P → ∃ w, R w`.
Lean constructs the new proof by taking `w = pick h` under the assumption
`h : P`. If `P` is false, this fact supplies no witness. The pass checks
that every occurrence of `h` in the conclusion belongs to the same value.
It first inspects the binder and application syntax. Ordinary data equations,
proofs stored in constructor fields, and instance-implicit proof arguments
keep their original encoding. This leaves the focused export's heartbeat
budget available for grounding those premises.

For example, `Part.get_mem` says that reading a defined partial value
produces an element belonging to it. The focused problem can express this
as `o.Dom → ∃ x, x ∈ o`. The usual wide export retains the original rule,
and a goal that mentions the selector also retains its original focused
form. The option is `vampire.irProofSelectorProjection`.
[Encoding](../VampireHammer/IR/ProofSelectorProjection.lean) ·
[Proof and empty-domain tests](../Tests/Frontend/ProofSelectorProjectionTests.lean)

### Follow-up export diagnostics

Fixed-premise Lean/Vampire experiments exposed the following differences
between a source theorem and its exported assertions.

* **Expose the list read and preserve Fin eta.** For
  `List.Vector.get_replicate`, the wide exporter now supplies the checked
  equation linking the vector read to the list read. Vampire can use
  `List.getElem_replicate` as its sole selected lemma. In the manual
  experiment on `List.Vector.get_set_of_ne`, the projected form alone failed.
  Adding checked `(⟨i.val, i.isLt⟩ : Fin n) = i` and the matching equation
  for `j` closed the proof. [Guarded carrier and projection code](../VampireHammer/IR/GuardedCarriers.lean)
* **Substitute one selected constructor witness.** For
  `List.Vector.tail_map`, `Vector.exists_eq_cons v` gives witnesses for
  the head and tail of `v`. With `vampire.irConstructorWitness`, Lean can
  open a selected existential of this form and rewrite the goal using its
  equality. Vampire then sees the constructor mentioned by `map_cons`
  and `tail_cons`. The tactic can return to the original goal when the
  rewrite or the search fails. This attempt needs at least 1,200 ms of
  solver time available and uses at most a quarter of the remainder,
  capped at two seconds. Discovery and proof reconstruction also have
  their own Lean heartbeat limits. [Witness substitution](../VampireHammer/IR/ConstructorWitness.lean)
* **Keep a shared witness in selected facts.** From a selected local
  hypothesis `y ∈ f '' s`, Lean can produce a value `x` together with
  `x ∈ s` and `f x = y`. This makes both properties available to Vampire
  with the same `x`. In `only` mode, `vampire.irConstructorWitness`
  enables this pass on the first sixteen sources. It keeps the original
  assertions and adds at most eight checked facts and four witness values.
  The pass skips the negated goal and adds nothing if fewer than two
  facts emerge. [Tests](../Tests/IR/SelectedWitnessTests.lean)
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
* an index fixed by local types and class instances, such as the identity
  ring homomorphism in a linear map type, still permits an ordinary
  application. Keeping the map visible in `(S * T) x` lets equality
  reasoning use `S * T = T * S`. A fixed local type family `β : α → Type`
  can likewise be a parameter in `Sigma β`. Predicates, applications
  such as `β i` with a data index, and variables bound by the formula
  retain the dependent encoding.
  [Fixed-index tests](../Tests/IR/FixedIndexTests.lean)
* anything else (a dependent application, a proof, a stuck match) becomes an
  **atom**: abstracted over the variables it mentions and declared as a
  constant whose meaning is that Lean term. An atom that is an instance of an
  existing atom family is that family applied, so `(a, b) ∈ R` of a
  hypothesis and `fun b => (a, b) ∈ R` of a lemma meet. Facts with binders
  (λs, dependent `∀`) are therefore translated first; if that order drops
  facts that the given order would keep, the given order is used;
* by default sets have an opaque sort `Set α` with a membership predicate.
  When `vampire only` runs sequentially with identifier hints and the
  alternative attempt monomorphizes a problem containing sets, it can
  collect the same premises afresh with sets represented as predicates.
  A goal that already uses membership in `Set α` keeps the opaque representation.
  An explicit `vampire.irSetsAsPredicates` setting fixes the representation
  for all attempts.

A bounded definitional equality check can canonicalize the sides of the
negated goal's equality. If Lean confirms the sides agree, Vampire sees a
reflexive equality and replay retains the original negated goal proof.
A local assumption that reduces to `False` also exports as `False`, with
the original local proof.

An existential over types or type families can hide an entire conjunction
inside an opaque atom. For example, from a selected
`h : ∀ n, R n → ∃ α : Type, P n ∧ Nonempty α` the exporter can also give
Vampire `∀ n, R n → P n`. Lean constructs the proof with `Exists.elim`
and conjunction projection. The pass runs when a selected source was
rejected or its existential conclusion became opaque. It keeps the
quantifiers and assumptions around that conclusion, projects only
witness-independent conjuncts, and tries at most twelve extra facts per
export. [Implementation](../VampireHammer/IR/ConsequenceProjection.lean)

Each IR fact is interpreted back into Lean and must be definitionally equal
to its source. If it isn't, the fact is reported as `dropped … during
export` and left out. If the negated goal is dropped, the route fails.

**Universes.** TPTP has none. A problem whose sorts span several universes
is exported universe-free (TF1, Vampire picks the instances), and also as a
ground variant (instances guessed by matching); both are searched.

By default Vampire can instantiate a lemma with `{α β : Type u}` at
`α := Nat` and `β := Type`. Lean rejects this candidate during grounding
because the first argument requires `u = 0` and the second requires `u = 1`.
With separate binders `{α : Type u} {β : Type v}`, the same pair is legal.
See [UniverseErasureTests](../Tests/IR/UniverseErasureTests.lean).
Enable `trace.vampire.routes` to see rejected candidates. A rejected match
can coexist with a valid proof using other instances.

Set `vampire.irEraseUniverses false` to ground facts with shared or fixed
levels before mixed-universe search. Setting `vampire.irGroundUniverses true`
takes precedence and grounds all polymorphic facts in that search.

After a mixed-universe polymorphic refutation, `vampire.irProofDirectedGrounding`
uses the proof's type occurrences to ground its cited input facts. The
smaller problem keeps the goal and datatype support and must yield its own
refutation that replays in Lean. This attempt requires at least a 25%
reduction in input facts and uses at most one second or one fifth of the
remaining search budget, whichever is smaller. The full grounded input
is used when the shorter attempt fails or the first proof uses choice
over an input symbol with an implicit definition.

When Vampire refutes the ordinary focused problem at mixed universes, the
full grounded search can start near the end of the focused second. An
actual timeout on that search makes the exact same ground input eligible
for one more attempt before the wide export. It gets at most 500 ms or
one quarter of the remaining tactic search budget, whichever is smaller.
The retry runs only when that increases the limit Vampire receives in
whole deciseconds. Lean replays the ground proof before closing the goal.

Some sorts stand for class records. When ordinary instance synthesis and
local witness search fail, replay can build a record from visible values.
For example, a value of `α` supplies the point of an `Inhabited α`, and
a subsingleton instance can justify uniqueness. The search allows two
constructor levels, at most two fields per level and 256 heartbeats.
It checks each completed witness in the current replay context, including
the proof restrictions of `vampire only`.

Function sorts can have witnesses even when their domains may be empty.
Replay tries an identity, an argument projection or a single-field
constructor under at most two binders. For a record of maps with at most
four fields, it can reuse the fields and laws of a visible record of the
same family, or check an inverse law by definitional equality. An arbitrary
law still needs evidence. These attempts have a 256-heartbeat limit and
Lean checks the completed witness.
[Class witness tests](../Tests/Replay/ClassInhabitationTests.lean)

Replay can also build a witness for a range whose name has disappeared
during normalization. For `{x // ∃ y, f y = x}` and the reversed equality,
it chooses a value from a provably nonempty domain and packages its image
with the existential proof. Neither the domain nor the image expression
may depend on `x`.
[Subtype witness tests](../Tests/Replay/SubtypeInhabitationTests.lean)

With `vampire.irProofDirectedGrounding` enabled, a validated same-universe
TF1 certificate can also trigger a ground retry when replay reports that
it has no `Nonempty` instance or local value for a sort. For facts with
one type parameter each, the retry first checks up to six observed closed
type constructors with no arguments for a common type with a Lean
`Inhabited` instance. If this fails or the facts have more parameters,
it tries one matching pass using ground occurrences from the decoded
proof, with up to four instances per fact. A ground function type may
then admit a projection as its witness. Both strategies share a
2,000-heartbeat export allowance,
capped to half of the remaining elaboration allowance. A TF0
rendering gets a fresh search of at most one second or one fifth of the
remaining allowance, whichever is smaller, and at least 100 milliseconds
must remain in that slice. Lean checks the new proof independently. If
the retry fails, the tactic reports the original replay error.

## 5. Facts over the ground problem

Vampire needs explicit facts to reason across Lean definitions. With
`vampire.irAlignDefinitions`, the plan can expose up to eight distinct
implications before grounding in `grind` and `plan` modes. For example,
`∀ u, Monotone (map u)` can provide `∀ u f g, f ≤ g → map u f ≤ map u g`.
The plan opens up to four successive applications of the same definition
and stops at a different predicate. It skips conclusions whose arguments
are all bound variables. [Tests](../Tests/Frontend/AppliedDefinitionTests.lean)

For `Subgroup.prod_mono_left`, opening `Monotone` introduces `A ≤ B`
and leaves `A.prod H ≤ B.prod H`. Opening both `Relator.LiftFun` layers
in the selected `Subgroup.prod_mono` gives
`∀ A B, A ≤ B → ∀ C D, C ≤ D → A.prod C ≤ B.prod D`. On the focused route
the observed product fixes both group types together. The original lifted
predicate can be omitted if no other fact mentions it. The negated goal,
the hypothesis, this implication and `le_refl` then form a four-assertion
problem. The focused export defers ground equations in this case. A wide
retry can still add equations for membership and other operations.
[Replay tests](../Tests/Frontend/QuantifiedExportTests.lean)

### Shared function arguments

The focused and reduced exports also look for a higher-order predicate
that one selected statement concludes and another assumes. For example,
`Metric.uniformity_basis_dist` supplies a family of sets of pairs.
`nhds_basis_uniformity` takes that family as a parameter. The goal
`Metric.nhds_basis_ball` mentions only the resulting balls. The name
`Metric.ball` alone does not tell Vampire which family of pairs to use.

The plan matches the shared `Filter.HasBasis` propositions in Lean.
It checks that the resulting neighborhood basis is definitionally equal
to the one in the goal. Writing `U` for the uniformity basis and `B` for
the ball basis, the three assertions are `U`, `U → B` and `¬ B`. Each
positive assertion has its own proof from a single selected source.
In `Filter.mem_nhds_iff` the same parameter passes through three supplied
statements, so the input consists of `A`, `A → U`, `U → B` and `¬ B`.

The pass considers at most twelve supplied statements and two successive
matches. An unambiguous local record such as `gi : GaloisInsertion l u`
can fix the functions in a selected law. A selected local predicate can
also fix parameters by its type. All unresolved proof arguments stay
quantified, including proposition-valued instance arguments. No fields
or library lemmas are added by this pass. If the aligned conclusion is
the goal and every matched statement survives translation, the focused
route can defer ground equations. The wide retry keeps the general laws.

For function equalities the plan can expose a wrapper that just forwards
indices. When the local hypothesis equates two matrix-vector products,
`Matrix.mulVec_single_one` can show its right side as `fun i => M i j`.
Lean checks the expansion and the exporter checks that it preserves
the translated type. If another statement mentions `Matrix.col`, the
plan keeps the shared name. [Regression tests](../Tests/Frontend/SharedPremiseTests.lean)

### Ground equations

The wide routes then add facts over the ground problem (`alignedFacts`).

* **Definition alignment** (`DefinitionAlignment`): expanded copies and defining
  equations of definitions unfolded in the goal or used on one side only.
  The `vampire.definitionalInverses` switch also controls checked inverse
  equations for observed unary functions and injectivity facts for eligible
  constructor projections. In `grind` mode with `vampire.unfoldingPlan`
  enabled, problems of at most 32 facts can extend the source plan at
  concrete instances. The exporter keeps the extension if it adds up to three facts
  and none of them applies a bound variable to multiple arguments.
  This still permits unary predicates. Larger expansions remain available
  in `plan` mode.
  [Diagnosing definition alignment](TACTIC_OPTIONS.md#diagnosing-definition-alignment)
* **Coercion facts.** The wide export adds copies of facts with coercions
  in `simp` normal form. With `vampire.coercionLaws`, it examines unary
  coercions and projections occurring in the problem. A record with one
  data field and proof fields can justify injectivity of the data projection
  by its constructor equality theorem. A record can also carry a proof of
  injectivity for a particular operation. For example, a record with
  `encode` and `other` of the same type can justify injectivity of `encode`
  through a proof field about `encode`. Lean checks the law against the
  observed operation. When the result is a function, `funext` also gives
  a pointwise extensionality law. Existing Mathlib lemmas supply laws for
  bundled coercions, including those exposed by an equation between bundled
  values such as `f = g` for monoid homomorphisms.
  [Coercion normalization](../VampireHammer/Export/CoercionNormalization.lean),
  [projection evidence](../VampireHammer/Export/ProjectionEvidence.lean)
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

  Workers also use already generated constructor equations. For an
  ordinary definition whose equations have yet to be generated, they can
  build the defining equation by reflexivity. Lean's recursion metadata
  and the recursors in the body determine eligibility. This also covers a
  definition that calls a helper declared in its own namespace.

* **Polymorphic equations** (`Instances.polymorphicEquations`). On the wide
  route, `vampire.irEquationClosure` also discovers definitions inside
  polymorphic premises. It opens the leading type and class binders locally
  and quantifies the resulting equations over the parameters they use.
  For example, a premise mentioning `Filter.Frequently` can expose its
  definition in terms of `Filter.Eventually` even if no ground fact mentions
  `Frequently`. This pass uses existing equation lemmas or reflexivity, with
  up to three rounds per premise, 16 equations and 2,000 heartbeats in total.
  It leaves concrete instance implementations and constructor values to the
  ground pass.

* **Iterative discovery** (enabled by default).
  On the wide route in equations and specialize modes, the exporter
  indexes selected polymorphic premises by the constants in their statements.
  Matching starts from the negated goal, aligned negations and selected
  local hypotheses. Each newly reached operation supplies a closed prefix
  that includes its type and instance arguments. This triggers matching
  against selected premises that mention the operation.

  Other input facts remain available to Vampire. They can trigger more
  specializations once they share an exact prefix with a reached operation.
  For example, a goal using multiplication on matrices can activate an
  equation about matrix multiplication that also exposes scalar multiplication.
  An unrelated multiplication on a different type cannot start a chain just
  because it has the same name. Discovery indexes waiting facts by prefix
  and schedules each at most once when a later match makes it relevant.
  The trace under `trace.vampire.routes` counts these later activations
  as `linked`.

  Each match keeps the original premise and adds a
  proof-checked specialization. The specialization and, when
  `vampire.irEquationClosure` is enabled, its definition equations can
  trigger further matches.

  With `vampire.unfoldingPlan` enabled, discovery also revisits the
  unfolding plan when the matching queue drains. It resolves one round
  over the selected inputs and new instances, tracking whether each came
  from the local context or a premise. This keeps vocabulary shared
  between the two sides unless the plan has another reason to open it.
  The pass applies the same decision to copies of the proof-bearing
  negated goal, new specializations and their unfolded descendants.
  Those copies reenter matching. Generated equations provide observations
  for matching but do not themselves request further unfolding.

  This runs after ordinary wide alignment in both grind and plan mode.
  The default `vampire.unfoldMode "plan"` additionally applies planned
  normalization before translation, including on the focused route.
  The worklist never replaces the original inputs.

  Per variant the worklist allows 256 tasks, four derivation steps,
  four instances per premise, 64 additional statements, 32,000 expression
  nodes across those statements and 10,000 Lean heartbeats. Jobs use up
  to 95% of the available heartbeat allowance so a late timeout can still
  leave time to return the checked facts. Final IR translation and prover
  search have their own costs. Use
  `set_option trace.vampire.routes true` to see the source, trigger, depth,
  statement size and task allocations. Disable the worklist with
  `set_option vampire.irIterativeDiscovery false`. To test it
  without the full alternative export, also set
  `vampire.irAlternativeAttempt` to `false`. Ground replay remains available.

Each native or grounded variant keeps its checked premises and negated goal.
Alignment reuses their symbols and appends the new facts that typecheck and
interpret back to their Lean statements. If an extra fact needs a more
general symbol interpretation, it can receive a fresh symbol. If the
enriched variant fails to render, the exporter renders the base variant.

## 6. Rendering

`renderProblem` picks the most restrictive dialect that can express the
problem: TF0, TF1, TH0, then TH1.

* First-order dialects use FOOL (`$o` as data, `$ite`).
* In THF, conditionals become an axiomatized constant `ite`.
* Recursive datatypes become Vampire `datatype` declarations (an extension of
  TPTP that needs the pinned Vampire), with structural induction switched on.
  In a sequential wide search the datatype rendering runs first so that
  a plain search cannot use the entire clock before constructor reasoning
  starts. With several workers the renderings can race.
* A problem that only TH0/TH1 can express is also encoded into first-order
  logic (`IR/Encoding.lean`: `Arrow`/`Pred` sorts, `app`, lifted λs,
  extensionality).

Three details matter when reusing the first-order encoding.

* Lifting `fun x y => x` gives two symbols. The outer function takes no
  captured arguments. The inner function takes `x` before it can be
  applied to `y`. Closing the two lambdas produces the same term, so the
  cache also compares the capture count and Lean type parameter sorts.
  [Lambda lifting tests](../Tests/IR/LambdaLiftingTests.lean)
* When a TF1 proof is grounded, its generated laws must work at the
  universes of the actual arguments. Function extensionality has separate
  levels for the domain and codomain. Predicate extensionality and the
  conditional laws each need one. For a partially applied global constant,
  the defining equation follows the constant's own type binders, including
  any shared levels. Lean checks the instantiated proof during replay.
  [Grounding tests](../Tests/IR/IRTranslationTests.lean)
* A polymorphic result can specialize to `Prop`. For example, a function
  of type `Nat → α` is represented by `Arrow`, but `Nat → Prop` normally
  uses `Pred`. If ordinary encoding or printing fails and the problem uses
  propositions as data, a bounded fallback uses an individual sort for
  propositions in data positions. It maps between the sort and formulas
  using two functions interpreted as the identity in Lean. Lean checks
  both round trips by reflexivity and compares every original assertion
  with its new interpretation. The fallback has a 2,000-heartbeat limit.
  [Proposition encoding tests](../Tests/IR/PropSortEncodingTests.lean)

`Output` keeps the table from every emitted name back to the IR, which the
proof decoder uses.

## Routes

One call exports the goal in several ways (`refuteMainGoal`). All draw from
one search clock (10 s in the benchmark).

With `vampire.irStagedExport`, the focused route first gives its usual
export 3,000 Lean heartbeats by default. It runs when more than one second
of solver time is available and instance grounding or definition alignment
is enabled. A retry under extra `Nonempty` assumptions goes straight to
the wide route. If the usual export finishes, Vampire can use that input
immediately. After a model, the first query on the refined problem gets
up to 200 ms. If Vampire finds a refutation, the ground search needed for
replay can use the rest of the focused second. If the export reaches its
heartbeat allowance, the tactic rolls it back and prepares a smaller
input from the same selected premises. This pass retains the goal and
source unfolding decisions, including the selected implications. In `grind`
mode it can add up to eight equations for definitions opened during
introduction or found inside the goal. This uses the ordinary equation
generator with a 1,000-heartbeat allowance. For example, a definition
inside a conjunction still needs its equation when introduction stops at
the conjunction. [Regression](../Tests/Frontend/GoalBinderTests.lean)
The reduced export defers general ground enrichment and instance
specialization. With `vampire.irInstances` enabled it still identifies
definitionally equal instance terms. In equations mode it can also retain
up to eight checked instance equations for polymorphic facts. These two
steps share another 1,000 heartbeats within the 12,000-heartbeat ceiling.
For example, the goal of `le_iInf_iff` and its premises can reach the same
order along different projections of a complete lattice. The reduced
export now gives Vampire the same order in both places.
[Regression](../Tests/Frontend/QuantifiedExportTests.lean)
Each checkpoint reserves at least half the caller's remaining heartbeats
when the caller has a limit. The negated goal must pass the usual round-trip
check before any input is sent. Each staged problem uses the same TPTP
dialect selection as the ordinary export.

The refinement looks for rejected or missing premises, opaque conclusions
and binders that still need an instance. It looks at the goal first and at
up to 24 existing axioms. A matching application can supply a checked
specialization of a premise, and a definition used on both sides can supply
a checked equation. Up to eight new facts can be added, including a
matched bundle of typing guards when no new specialization is available.
The exporter retains the base assertions and their symbols, appends the
accepted facts, and searches again if the rendered input changed. With
`vampire only`, the refinement
uses the chosen proofs, including when it synthesizes instance arguments.

For example, suppose `a : Fin 1`, `hp : P 1 a` and the selected rule is
`∀ n (x : Fin n), P n x → Q n x`. A translation that loses the connection
to this rule can admit a model with `P 1 a` true and `Q 1 a` false.
The occurrence in the goal supplies the index `1`. Applying the original
Lean proof to `1` gives a rule that Vampire can use at `a`.
[Checked example](../Tests/IR/TargetedEnrichmentTests.lean)

### Focused specialization after a TH1 timeout or TF1 model

With `vampire.irFocusedSpecialization`, a TH1 export that finishes within
the initial checkpoint gets up to 500 ms for the first query. A refutation
can use the rest of the focused second for grounding. Only a timeout on
the initial query triggers a second export. It specializes the same premises at the
instances in the problem and encodes remaining higher-order applications
in TF0 or TF1. The unfolding plan stays the same. The retry has a
6,000-heartbeat export checkpoint and shares the focused second. An
unavailable encoding or a failed retry leaves the wide route available.

A TF1 model can leave concrete operations disconnected. After targeted
refinement fails, the tactic can specialize the same premises and try
a strictly smaller first-order input. There is no advance reservation
for this case. The tactic uses at most 300 ms of the remaining focused
second for the initial query and can use the rest for ground replay.
The export checkpoint is the smaller of 3,000 heartbeats and
`irStagedExportHeartbeats`.

If the initial checkpoint expires, the staged route may still reach
a full focused TF1 query. A model there permits a compact retry using
`specialize` at directly matched instances. It has a 20,000-heartbeat
export checkpoint and runs Vampire only if the input shrinks and the
focused second still has time left.

These retries require staged export, instance processing in `equations` mode,
`irAlternativeAttempt` and `irEncoding`. They skip clause feedback
probes and requests containing arbitrary terms, since elaborating a term
twice can run tactics twice. To compare the original timing on identical
premises, disable only `irFocusedSpecialization`.
[Route tests](../Tests/IR/ProofDirectedGroundingTests.lean) ·
[Fixed-premise comparison](../Tests/testdata/fixed-premises/README.md#polymorphic-export)

### Trying a smaller input after timeout

A focused timeout can also leave a large input full of definition
equations. With `vampire.irPlanRetry`, Lean can make one more specialized
export using a single unfolding plan across all premises. This retry runs
before wide search, only when at least two seconds remain and the focused
ground retry has no pending proof. It uses up to 500 ms of the remaining
solver budget. It submits a query only if the resulting TF0 or TF1 text
is smaller than the previous focused input, including a specialization
if one was attempted. The export costs at most twice the staged heartbeat
allowance, capped at 6,000.

The eligibility checks for focused specialization also apply here, except
that a timeout in any regular focused dialect can qualify. This requires
definition alignment and problem-wide planning. An explicit `unfoldMode`
or a request to unfold or equate specific definitions keeps the chosen
policy throughout. Set `vampire.irPlanRetry false` to isolate the effect
of this retry.
[Route tests](../Tests/IR/ProofDirectedGroundingTests.lean)

### Using a saturation set

After a focused `Satisfiable` or `CounterSatisfiable` result, a short
`negated_conjecture` clause can reveal a predicate that stayed folded.
For example, a predicate defined through a record projection may reduce
to `∃ y, P y ∧ R x y`. Exposing that body lets Vampire use a witness
already supplied by the selected premises.

With `vampire.irSaturationRefinement`, the exporter matches exact symbol
tokens against the same rendering, including type instances in monomorphic
dialects. A goal clause such as `sF0 != sF1` may refer only to names
introduced by Vampire. The exporter follows up to 32 short positive ground
naming equations such as `c3_f(c2_x) = sF0` within the same block.
It inspects up to 24 closed applications, goal first, including guards of
matching implications. When a symbol on either side of an equality
survives, it checks both sides. A data reduction must lead to a known
head symbol, a local value or a literal. Lean checks each reduction by
`Iff.refl` or `Eq.refl`. The solver text supplies no terms or proof steps. This
works with the regular Vampire binary and with `vampire only`. The separate
[clause feedback experiment](CLAUSE_FEEDBACK.md) can retrieve other lemmas.

The pass uses a complete SZS saturation block from output of at most
64 KiB. It looks for clause bodies under 384 bytes with at most four
literals. A reduction may expose a logical connective, quantifier or
local predicate and add at most 128 expression nodes. It uses spare
slots within the same eight facts and shares the refinement budget.
Disabling `vampire.irAlignDefinitions` or `vampire.irDefinitionEquations`
also disables these reductions.
[Implementation](../VampireHammer/IR/Saturation.lean) ·
[Fixed-premise comparison](../Tests/testdata/fixed-premises/README.md#saturation-refinement)

### Focused search limits

When direct proof search is enabled, Lean can close the goal from the
collected facts before invoking Vampire. Otherwise the first search on the
reduced problem gets up to 200 ms. If its proof requires a ground search
for Lean replay, that search can use the remaining staged allowance.
Refinement can use whatever remains of the combined 400 ms. These
attempts draw from the focused route's one-second **solver** allowance.
Lean preprocessing has a separate heartbeat limit. The regular focused and
wide routes can still run after the early searches. Use
`set_option trace.vampire.routes true` to see which route sent a query and
which proof replayed. [Focused search](../VampireHammer/IR/Frontend.lean) ·
[Targeted refinement](../VampireHammer/IR/TargetedEnrichment.lean)

| Route | What it exports | Budget |
| --- | --- | --- |
| Focused | collected facts, hints' bridge lemmas and targeted support such as induction instances, with duplicate and reflexive axioms pruned | at most 1 s of search |
| Unfolding plan retry | a smaller specialized first-order input after a focused timeout | up to 500 ms before wide search |
| Wide | everything above, in each rendering: native, ground variant, first-order encoding | the rest |
| Alternative | the wide export in the other instance mode (`monomorphize` by default) | raced in parallel, or a share of the clock after the wide route in sequential mode |
| Routed slices | the sequential schedule of the wide renderings: higher-order first, then first-order, then higher-order with another strategy | fixed shares of the clock |

In sequential search the wide route normally leaves 30% of its remaining
solver time for the alternative. With `vampire only` and at least four
seconds left, the default equations route leaves 55% for the monomorphic
retry. This gives Lean more time to recover a proof that needs a specific
instance. An explicit `vampire.irAlternativeShare` overrides both defaults.
[Search clock tests](../Tests/IR/RoutedSlicesTests.lean)

### Using the supplied premises directly

When a selected theorem needs a class instance, another supplied instance
can identify the intended type. For example, an instance with conclusion
`C (OrderDual α)` suggests instantiating the `[C β]` parameter of another
theorem with `β := OrderDual α`. This can reverse an inequality. The
specialization step considers up to four unary type synonyms and six
carriers already present in the goal. It checks the full application in
Lean and does no search for additional theorems.

With `vampire.directProof` enabled, `vampire only` first tries the selected
facts on the original goal for one to twelve identifier hints without
explicit unfolding instructions. A rule about whole functions can match
there before function extensionality changes the goal to a pointwise
equality. This check also keeps the original premise statements. For
example, a rewrite mentioning `x ≠ 0` can match that exact notation
before the exporter unfolds it to `¬ (x = 0)`.
A second check with the original statements is possible after goal
preparation introduces binders. All hints must still be identifiers.
[Original goal tests](../Tests/Frontend/SelectedOriginalGoalTests.lean)

For equalities at a named type that reduces to a function type, the
direct proof can use up to four applications of function extensionality
and then propositional extensionality for predicates. The attempt costs
at most 600 heartbeats and leaves the carrier folded for export on
failure. For equivalences it can also split a subtype quantifier into
a value and its membership proof, or transfer a single proof field
between records with definitionally equal field types. These structural
steps require no additional selected premises.
[Pointwise and structural tests](../Tests/Frontend/SelectedPointwiseTests.lean)

If that first attempt fails, the tactic can work backwards from the
original goal through a chain of selected rules. For example, with
`P`, `P → Q`, `Q → R` and `R → S` it can prove `S` even if another
rule for `S` leaves an unsolvable subgoal. Each application gets fresh
universe levels. The search can introduce hypotheses within a branch
and try introductions for `True`, `And`, `Iff`, `Exists`, `Eq` and `HEq`.
In this rule search, constructors of user-defined propositions must be supplied explicitly.
This step uses at most 24 selected facts,
a depth bound of five and up to 250 of the direct proof heartbeat budget.
It does not look up additional lemmas or try an instance search to close
an explicit proof obligation.
[Rule chain tests](../Tests/Frontend/SelectedChainTests.lean)

When that search fails, the original goal can also determine how to use
a supplied rule about an ordered type. For example, `symmDiff_eq_left`
interpreted on `OrderDual α` gives `bihimp_eq_left` on `α`. The supplied
lemma can omit all mention of `OrderDual`. To find the type synonym the
tactic examines the carrier keys in Lean's `LE` instance index. It accepts
only unary identity definitions with an active dictionary of the form
`⟨fun a b => h.le b a⟩`. The index supplies no proof premises. Lean must
synthesize the dictionaries and check the complete application against
the goal.

This step considers up to four selected quantified constants among at
most 24 facts. Only unary classes carrying `LE` or `LT`, including through
a parent class, qualify. It checks up to 384 carrier keys, tries at most
two reversed type synonyms and uses up to 1,100 heartbeats within the
original direct proof budget.
[Reversed order tests](../Tests/Frontend/ReversedOrderTests.lean)

The direct proof step can use one more
selected rule to discharge each of up to four premises left by a direct
application. For example, `sInf_le_sInf` requires a subset proof. After
introducing an element and its membership proof, the tactic can apply a
supplied monotonicity lemma to finish the branch. These local binders are
available only within that branch. It can also discharge a reflexive
equality or simplify a quantified premise with the selected equations.
When the rule introduces an assumption, conditional rewrites can use
that assumption alongside selected propositions. For example, measure
extensionality introduces a set and a proof that it is measurable. The
latter justifies rewriting the image measure at that set. An equality
left by simplification can close by reflexivity.
[Guarded rewrite tests](../Tests/Frontend/SelectedGuardTests.lean)

For equality and equivalence goals, direct proof can also rewrite with
selected equations and equivalences, including polymorphic ones. It starts
with an empty simp set. If one side's head occurs on the other side, as in
`op (map f x) = f (op x)`, it can also try the planned unfolding of the
goal. Both steps share the existing `vampire.directProofHeartbeats` budget.
[Tests](../Tests/Frontend/SelectedApplicationTests.lean)

For example, given `f 0 = c` and a map law about `f`, a goal mentioning
`c` might need the equation in reverse. The tactic tries this direction
once per candidate, for at most two equations whose left head is missing
from the goal and present in another selected fact.

With one to twelve named hints and `vampire.unfoldingPlan` enabled,
`vampire only` can also try a shared unfolding plan before export. This
pass considers at most sixteen premises including local hypotheses.
It simplifies the goal with the supplied propositions after exposing the
same definitions in those propositions. Lean checks the resulting proof
in the original context. If a rewrite reaches the recursion limit, the
tactic discards that attempt and continues with the original goal.
[Tests](../Tests/Frontend/SelectedRewriteTests.lean)

Sequential `vampire only` calls with identifier hints can try a direct proof
of each field before the first full search. The same step is available for
a property class when the user gives explicit identifier hints, as in
`HasSheafCompose` with a composition lemma. The tactic introduces the field
binders, specializes the supplied facts and checks each proof in Lean.
For instance, a pointwise order hypothesis `h : f ≤ g` can supply `h i`.
If any branch remains open, the tactic restores the original goal. This
step uses the direct proof heartbeat limit and requires decomposition and
direct proof to be enabled.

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

A `Satisfiable` result gives a verdict about the exported premises and
negated goal. The Lean hypotheses may admit a counterexample, or the
export may have lost a connection needed for the proof. To investigate
the second possibility, compare the selected premises with the assertions
in the route trace. Look for an opaque conclusion, two symbols for the
same operation, a missing defining equation, or a polymorphic premise
without a usable instance.
