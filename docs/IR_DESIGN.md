# Polymorphic IR

The `vampire` tactic proves goals through the modules under
[`VampireHammer/IR/`](../VampireHammer/IR.lean): Lean facts → IR → TPTP →
Vampire → decoded, validated IR proof → replay with the shared inference
handlers → kernel-checked proof. The package does not depend on lean-auto
any more; the few pieces it used (the fact type `Lemma`, `ite'` and some meta
helpers) are in `VampireHammer/Lemma.lean`.

## Language

A rank-1 polymorphic simply typed lambda calculus, matching TPTP's TF1/TH1:

```lean
inductive Ty | var (i) | prop | con (id) (args : List Ty) | arrow (dom cod)
inductive Tm | bvar (i) | const (id) (tyArgs) | builtin (b) (tyArgs) | app | lam (ty) (body)
```

* Built-ins: `true false not and or imp iff`, plus `eq all ex ite` with one type argument.
  Quantifiers are `all`/`ex` applied to a `lam`.
* Facts are closed formulas with prenex type parameters.
* There are no dependent types and no proof terms. The IR is not reflective:
  replay will produce ordinary Lean proofs.

| Module | Role |
| --- | --- |
| `Basic` | Types, terms, declarations, problems; substitution, lifting, eta expansion of built-ins |
| `Check` | Structural type checker (cheap; for reified and decoded terms) |
| `Reify` | Lean `Expr` → IR |
| `Interpret` | IR → Lean `Expr` |
| `TPTP` | Rendering as TF0, TF1, TH0 or TH1, with the reverse name table |
| `Proof/Syntax` | Vampire's TFF/THF proof items → named `Raw` syntax, annotations |
| `Proof/Decode` | `Raw` → typed IR steps, prover symbols, parents-first order |
| `Proof/Validate` | Input steps restate their facts; every step interprets to a well-typed Lean proposition |
| `Replay` | Decoded proof → Lean proof of `False`, through `Backend.reconstruct` |
| `IteAxioms` | Conditionals as an axiomatized constant, for THF |
| `Frontend` | `translate`, Vampire invocation, `decodeProof`, `vampire` and `vampire_export`/`_status`/`_decode` |

## Reification

* A global constant `(α₁ … αₖ : Sort _) → τ₁ → … → τₙ → σ` with non-dependent,
  non-proof `τᵢ` becomes a constant with `k` type parameters. Instance
  arguments are therefore ordinary term arguments, typed by class type
  constructors (`HAppend(T0, T1, T2)`).
* A global type former `(α₁ … αₖ : Sort _) → Sort _` becomes a type constructor.
* Anything else is **atomized**: abstracted over the bound term variables and
  type variables it mentions, then declared as a constant (or type
  constructor) whose interpretation is that closed Lean term. Atomization is
  the fallback for every structural failure, so it fails only when the
  subterm's own type has no IR translation (dependent types, proofs). The
  failure then moves outwards to the nearest enclosing subterm that has one.
* Atoms are keyed by the abstracted `Expr`, with metadata erased. Terms that are
  definitionally equal but syntactically different (for example two instance
  paths) stay distinct symbols; instance canonicalization (below) removes the
  common cases. Opaque *sorts* are identified up to definitional equality at
  instance transparency when they are created, so `Submodule F F inst …` is one
  sort whichever instance path spells `inst`. Their canonical universe
  parameters may be instantiated in this comparison (a lemma's
  `(a b : α) → Decidable (a = b)` over `Type u` and the goal's over `Type`),
  and the more general key is kept as the sort's meaning.
* An atom abstracts over the goal's local types as well as over the type
  variables it mentions (unless another free variable of the atom has a type
  that mentions the local type), and over the proofs among its direct
  arguments: the goal's `@invFun α β ⟨a⟩` is the atom `@invFun T0 T1 h` at
  `α`, `β` and the proof, the same symbol as in a lemma about
  `invFun`. Atom keys are identified up to their canonical universe
  parameters, keeping the more general key (`Sort u` over `Type u`), as for
  sorts.
* A proof is always one atom, never split into a function and arguments (the
  function's type would be a proposition, an opaque sort). Proof atoms of
  definitionally equal propositions are one symbol (proof irrelevance), so
  `l.getLast h₁` and `l.getLast h₂` are the same term.
* A class-valued dependent function type is an opaque sort only when it is a
  family of instances (`DecidableEq α`, unfolded to
  `(a b : α) → Decidable (a = b)`), with binders independent of each other. A
  structure constructor's type (`SemilatticeInf.mk`, with proof fields about
  earlier fields) is a function, not a sort.
* Type abbreviations and type synonyms are unfolded before a sort is chosen
  (`α ≃o β` is `RelIso (· ≤ ·) (· ≤ ·)`, `Colex α` is `α`, `WithTop α` is
  `Option α`): Lean identifies them definitionally, and normalization may
  leave one spelling in a type argument and the other in an instance's type.
  `Set α` stays a set when sets are opaque. Since interpretation then
  synthesizes the `Decidable` instance of a conditional at the unfolded type,
  the faithfulness check accepts conditionals up to their `Decidable`
  instances, which replay bridges (`ite_eq_ite'`).

## Universes

TPTP has no universes. Each declaration's `Interp` lists universe parameters to
re-infer at every use, by unifying its binder sorts with the sorts of the Lean
type arguments. A global constant is universe-polymorphic only if its type
parameters' sorts determine all of its levels; otherwise it is keyed by its
concrete levels. A parameter that stays undetermined keeps its original name.

When specializing a selected premise, the exporter also compares compound
universe expressions with occurrences of the same constant in the goal and
ground facts. For example, `Ordinal.lift_id'` can supply `Ordinal.lift_id`
when the two levels of the observed lift coincide. A bounded search accepts
a substitution when the entire universe argument list matches and applies
it to both the premise statement and its proof.

TF1/TH1 proof steps are polymorphic over all of `$tType` at once, while Lean's
types live in universes, and replay instantiates type parameters as
`NonemptyType.{0}`. A problem whose sorts are all in `Type` is searched and
replayed polymorphically. For a problem whose sorts span several universes
(nearly every Mathlib theorem: `G : Type u`, with `ℕ` and `ℤ` brought in by
`nsmul`/`zsmul`), universes are *left out* of the export:

* **Export.** By default even facts with fixed or shared levels keep their
  type parameters. With `vampire.irEraseUniverses false`, only facts whose
  type parameters have independent, freely instantiable levels
  (`Fact.universeFree`) remain polymorphic in mixed-universe search.
* **Search.** Vampire can choose type arguments that violate the original
  universe constraints. Its refutation guides the next search.
* **Ground proof.** Grounding matches type expressions against occurrences
  in the problem and proof. Lean infers levels jointly for all the type
  arguments of each candidate application and skips incompatible candidates.
  The resulting TF0/TH0 problem must yield a proof that replays in Lean.
  Direct polymorphic replay also checks each argument against its binder.

The ground problem (instances guessed by matching before the search) races
against the universe-free TF1 problem as a second variant, with the
first-order encodings of both if they are higher-order. Neither dominates:
TH1 is weaker than TH0 and its encoding, while the guessed instances may miss
the ones a proof needs. `vampire.irGroundUniverses` uses only the ground
problem.

Making a problem ground (`IR/Monomorphize.lean`) replaces polymorphic facts by
their instances at the ground types they meet: the type arguments of their
polymorphic occurrences (constants, built-ins, binder types) are matched
against ground occurrences, for a few rounds, at most 8 instances per fact.
Patterns that are only a type variable (a binder of type `T0`, `=` at `T0`) are
not used, and no type parameter is instantiated with a class type: both only
produce junk such as `SemilatticeSup (SemilatticeSup α)`. Lean statements and
proofs are instantiated at the corresponding types with their universe levels
re-inferred.

## Faithfulness check

`translate` interprets every reified fact back into Lean and requires
`isDefEq` with the source statement. A proof of the source is then a proof of
the IR statement, which replay will rely on. A fact that fails the check is
retried with `ite` as an atom: the built-in re-synthesizes the `Decidable`
instance. If it still fails, the fact is reported as rejected.

When an application has incompatible IR argument sorts, the exporter can
retry that fact with local type checks. It represents the problematic
subterm by an atom with a Lean interpretation and rechecks the enclosing
fact. This can preserve an equality or equivalence that Vampire can use even
when its operands involve different representations of a dependent type.

## TPTP dialects

`Problem.toTPTPAuto` chooses the most restrictive dialect that works: TF0, TF1,
TH0, then TH1. Problems with type parameters go straight to TF1/TH1.
Monomorphic dialects mangle ground instances of polymorphic symbols into fresh
names. `Output.sorts` and `Output.symbols` map every emitted name back to the
IR.

* First-order dialects use FOOL for propositions as data: `$o` arguments,
  `$o`-typed variables and quantifiers, and `$ite`.
* Vampire's THF has no `$ite`. When only a higher-order dialect can express
  a problem that contains conditionals, `renderProblem` renders it again with
  `Problem.withIteAxioms` (`IR/IteAxioms.lean`). Conditionals become a
  constant `ite : !>[T]: ($o > T > T > T)` meaning `@ite` with the classical
  instance, plus two axioms `P ⇒ ite(T,P,X,Y) = X` and `¬P ⇒ … = Y`, proved by
  `if_pos`/`if_neg`. TH0 gets one ground pair per type at which a conditional
  is used. The extended problem is what gets decoded and replayed, so no other
  stage needs to know about it.

## Proof decoding

Decoding has two stages. `Proof/Syntax` turns TFF and THF items from the TPTP
parser into one named syntax, `Raw`, without resolving names. Types and terms
share it, since TF1/TH1 pass types as ordinary arguments. `Proof/Decode`
resolves names through `Output.sorts`/`Output.symbols` and types every term as
it builds it:

* Leading `$tType` binders become a step's type parameters. Type quantifiers
  anywhere else are rejected, as rank 1 requires.
* Vampire can print an equality between two type applications as
  `c @ A != d @ B`. The decoder uses the symbols' declared types to recover
  the two operands and checks that they have the same type before replay.
* Symbols Vampire declares itself (`sK0`, `spl…`, `db0`, `vLAM`, …) become
  constants with `interp := none`. Their kind and introducing step come from
  `new_symbols(kind, […])`. Replay must bind them; `Proof/Validate` binds them
  to locals of their interpreted types.
* A symbol Vampire uses without declaring it (the predicate naming a
  propositional conditional, `iG0` of `fool_ite_definition`) gets its type
  from the step that introduces it: `name(x̄) <=> φ` makes it `$o`-valued,
  `name(x̄) = t` gives it the type of `t`. Only monomorphic types are inferred.
* Input steps are linked to their facts through the `file(…, name)` source.
  Vampire may echo an input reordered, notably in THF (`Q | ∀ f, P f` for
  `(∀ f, P f) | Q`). Validation compares modulo double negation and the
  commutativity of `∧`, `∨`, `↔` and `=`, and replay's input check proves the
  echoed statement from the fact.
* Rule certificates use the shared `Backend.Certificate`/`Backend.Metadata`
  representation, the one the backend reads. Unifiers can bind
  type variables to types (`b(X0, t1_Nat)`).
* Steps keep the printed tree: no connective re-association or other
  normalization happens during decoding.

## Premise collection

`vampire [facts] (unfold := [f]) (defeq := [g])` collects premises in two
layers. Without a fact list it uses `[*]`; `vampire only` restricts it to the
listed facts (`vampire.onlyFacts`), and any other `(name := value)` sets the
option `vampire.name` for the call.

Goal preparation can expose a defined, universally quantified property of
a composite map when it finds the same property among the selected facts
for every stage. It checks the expanded goal by definitional equality and
introduces the checked component proofs alongside the ordinary goal binders.
The original hints remain available for collection.
[Composition laws](../VampireHammer/Export/CompositionLaws.lean)

* **Base** (`VampireHammer/Premise.lean`): the negated goal,
  the hypotheses introduced from the goal by goal preparation (always), the local hypotheses (`*`), explicit hints, the definitional equations of
  `defeq` definitions (`getEqnsFor?`, or the unfolding equation of a
  non-recursive definition), and the definitions in `unfold`, unfolded
  everywhere in dependency order. Collection classifies each hint by its
  elaborated type.
  * a proposition becomes a premise;
  * `Nonempty α`/`Inhabited α`, possibly under binders, becomes an inhabitant
    of `α`, which replay can use for a sort without an instance;
  * anything else becomes a data hint, for the enrichment's data witnesses
    and coercion bridges. A selected structure value with resolved type
    parameters can additionally contribute its direct data fields as
    replay witnesses. The field scan skips proofs, types and functions.

  A global theorem is used as its polymorphic constant. Leftover
  metavariables are universally quantified, and leftover universe
  metavariables become level parameters `_vampire_u.i`, which replay
  instantiates. Duplicate hints are merged. Every statement is normalized by
  reducible unfolding at each subterm, with projections written as projection
  functions. Class operations at instances stay folded
  (`isClassOperation`): `@LT.lt ℕ instLTNat x y` would otherwise unfold
  through the reducible instance to `Nat.lt`, which no longer meets a
  polymorphic lemma's `@LT.lt α (toLT …)`. Instance equations relate the two
  instead. Class abbreviations (`DecidableEq α`) stay folded too.
* **Enrichment** (`Export.Internal.enrichFacts`) supplies structure and
  typeclass laws, attribute, sibling and suggested lemmas, data witnesses,
  instance and projection definitions, constructor facts, law instances,
  coercion bridges, `Bool` facts and `decide` facts. It exchanges `Lemma`
  values (`VampireHammer/Lemma.lean`).
* **Unfolding** (`UnfoldingPlan.Plan.sources`) applies the goal's decisions
  to the collected facts before translation. Fixed-premise calls use the
  same pass. A selected implication carries its source derivation and proof.
  The ground pass extends this plan independently for each rendering.
* **Structure projections** (`constructorProjections`), added as facts: `∀ fields, proj (mk fields) = field` for independent fields;
  ground `proj (mk args) = arg` for the constructor applications of the
  source, which also covers dependent proof fields; and
  `proj₁ s = proj₁ t → … → s = t` over a structure's data fields, certified by
  cases and proof irrelevance.

## Instances

The prover does not see Lean's definitional equalities. A lemma such as
`add_comm : ∀ {α} [inst : AddCommMagma α] (a b : α), a + b = b + a` writes
its `+` as `hAdd(instHAdd(toAdd(inst)), a, b)`, while a goal on `ℕ` writes
`hAdd(instHAdd(instAddNat), x, y)`. The two instance terms are equal by
unfolding, but for Vampire they are unrelated, so the lemma never applies.
`vampire.irInstances` bridges this in one of three modes
(`vampire.irInstanceMode`, `IR/Instances.lean`). All three match each
polymorphic fact's *instance prefixes* (`@HAdd.hAdd α α α inst`, up to the
last instance argument) against the ground prefixes of the problem. Type
parameters and universe levels are pattern variables, instance binders are
synthesized, and Lean's unifier works at instance transparency. All three also
replace closed instance terms that are definitionally equal by the first one
met. Local instances (free variables of class type) take part, and two
instances of one class at differently spelled types are also compared at
default transparency, within a small budget: an instance transported along a
type synonym (`Colex.instAdd α inst` and `inst`).

* **`"equations"`** (the default; `"monomorphize"` is then tried as the alternative attempt, `vampire.irAlternativeAttempt`). The fact stays polymorphic, with its instances
  as variables of class sorts (`! [X0: IRComm(T0)] : …`). At each match, the
  fact is instantiated in Lean only to read off its ground instance prefixes.
  For every instance argument that differs from the problem's, the equation
  `lemma's argument = problem's argument` is exported, proved by `rfl`:
  `instHAdd(ℕ, toAdd(ℕ, I)) = instHAdd(ℕ, instAddNat)`, with `I` the
  synthesized instance. Superposition into the lemma unifies its instance
  variable with `I` and rewrites its operation to the goal's. The prover does
  the instantiation, and one equation serves every lemma that shares the
  instance path. Constants are not specialized in this mode, since a symbol
  for the goal's `+` would hide it from the polymorphic lemma. A prefix may
  include a raw literal before its instance (`@OfNat.ofNat α 2 inst`). When
  the matched prefix is a whole value rather than a function, the two values
  are equated too: a numeral is often one atom for the reifier, which then
  never shows its instance argument. The lemma's `2` at a semiring,
  `ofNat(ℤ, Int.instSemiring)`, thus equals the goal's literal `2 : ℤ`. A
  ground atom that instantiates an existing parametric atom (the lemma's
  numeral family at `ℤ`) is reified as that atom applied
  (`Reify.atomFamilyInstance?`) rather than merged with a defeq ground atom.
* **`"specialize"`** tries a focused export that specializes closed operations
  and replaces only directly matched selected premises. Its wide export
  keeps the general facts and operation symbols and retains checked
  instances of selected premises from the equations pass,
  up to two per premise and twelve in total. The copies use the problem's
  canonical dictionaries. They do not seed another round of this pass.
  The optional alternative uses plain equations. Neither route requests
  full instance monomorphization.
* **`"monomorphize"` (the alternative attempt).** The fact is instantiated at each match (its proof
  applied accordingly; at most 8 per fact) and a ground instance prefix
  becomes one symbol (`c0_hAdd : ℕ × ℕ > ℕ`), so no class types become sorts.
  Prefixes that mention type variables are not specialized, since a key on
  `List.{u}` could not be shared with one on `List.{0}`.

All three are definitional, so source proofs and replay are unchanged. In the
equations mode, a type argument of a polymorphic symbol must be nonempty in
replay. A local type without an element (`α` in `xs ++ ys` with no `a : α`)
therefore makes the first attempt decline, and deferred inhabitants prove it
on a second run.

### Binders the IR cannot quantify over

A fact's leading binder that the rank-1 IR cannot quantify over used to make
the rest of the fact one opaque atom (`∀ T0 X0, atom(T0, X0)`), useless to the
prover. `Instances.unrepresentableBinders` finds them:

* a type family (`β : α → Sort v`, as in the `Function.update` lemmas);
* a binder other than a proof whose type mentions an earlier term binder:
  `[OrderTop α]` after `[LE α]`, `[Decidable p]` after `p : Prop`,
  `P : RingPreordering F (Field.toCommRing F inst)` after `[inst : Field F]`;
* a proof binder of such a type that the statement uses
  (`WithTop.instMonoidWithZero α inst₁ inst₂ inst₃` with
  `inst₂ : NoZeroDivisors α (… inst₁)`);
* an instance binder that the type of an argument depends on (`⊥ : Ideal α
  inst` in `Ideal.IsPrime ⊥`).

`Instances.groundUnrepresentable` replaces such a premise (before instance
equations and canonicalization) by instances in which every binder is
representable. Its binders up to the last such one, or up to the last class or
type binder, are pattern variables. Applications in the fact are cut after
their last argument that mentions one of them, and these patterns are matched
against the problem's applications of the same constants at instance
transparency. The most specific matches come first (at most 8). Instance
binders that no match assigns are synthesized; other binders, proofs
included, stay quantified. A premise with unrepresentable `Decidable` binders
also gets the variant with classical instances. It is equivalent, since
`Decidable` is a subsingleton, and keeps `ite_eq_right` or
`Decidable.not_not` general for conditionals, which reification reads without
their instances. A premise without a representable instance is kept as it
was.

Grounding is incremental: the applications of the instances found for one
premise are matched by the premises after it (an instance of `Nat.sInf_def`
supplies `@Nat.find p inst` for `Nat.find_min'`), and premises left without
instances are retried once at the end. Applications with bound variables
contribute their longest closed prefix (`@Nat.find p inst` of
`@Nat.find p inst h` under `∀ h`). A pattern longer than such a prefix is
compared with it up to the prefix's length (`update ?f ?a ?v ?a` with
`update f a b` of `update f a b x`).

### Type families

A goal over a local type family `β : α → Sort v` (not a predicate, `v ≠ 0`)
has fibers `β x` that depend on a term, which no IR sort can. `IR/Fibers.lean`
rewrites every fact that mentions such a family, directly or through the type
of a local, into a form over the single type `PSigma β`:

* a dependent function `g : (a : α) → β a` is used through
  `pack g : α → PSigma β` (`pack g x = ⟨x, g x⟩`);
* a dependent predicate `p : (a : α) → β a → Prop` through
  `pred p : PSigma β → Prop` (`pred p ⟨x, t⟩ = p x t`);
* an equation in a fiber `u = v : β e` becomes `⟨e, u⟩ = ⟨e, v⟩`, and an
  equation of dependent functions `f = g` becomes `pack f = pack g`;
* a binder pair `∀ x (b : β x)` (or `∃`) becomes one binder over `PSigma β`.
  A quantifier over dependent predicates becomes one over `PSigma β → Prop`,
  since the two correspond by currying.

The rewriting is `simp` with these bridge lemmas instantiated at the goal's
families and dependent predicates. The rewritten fact is proved by `Eq.mp`
from the original, so translation, search and replay are unchanged. For each
packed function and each pair in the result, the definitional first
projections `∀ x, (pack g x).1 = x` and `⟨e, t⟩.1 = e` are added. A single
fact over all `g` would quantify over dependent functions again. The encoding
runs after grounding (which instantiates a lemma's family binder `β` with
the goal's) and before type binders are hoisted.

Out of scope: dependent instances on the fibers (`[∀ i, Lattice (β i)]`),
families composed with a function (`β ∘ g`), and quantifiers over dependent
functions. Not every function `α → PSigma β` is a `pack g`, so such a
quantifier stays unrepresentable.

After grounding, the type binders of a premise's leading `∀` prefix move to
its front (`Instances.hoistTypeBinders`): `∀ {c : Prop} {α : Sort u} (t : α),
…` becomes `∀ {α} {c} (t : α), …`, so that `α` is a type parameter rather
than a quantifier over types inside the fact.

### Structure laws

For every structure (not class) that the problem mentions, through a
projection, its constructor, or a binder or local of its type, whose fields
are all independent data, `IR/Structures.lean` exports its eta law
`∀ ps x, S.mk ps x.1 … x.n = x` and its projection laws
`∀ ps f̄, (S.mk ps f̄).i = fᵢ`. Both are polymorphic in the structure's
parameters and proved by `rfl`. These are the facts the former lean-auto route derived from its
inductive-type information (`Prod.eq_iff_fst_eq_snd_eq` needs the eta law).
Replay determines the universe levels of a polymorphic fact from the sorts of
its type parameters first, since such statements are equal by reduction
without unifying them.

### Introduction laws

The premises give the projections of a Prop-valued structure or class
(`IsDomain.toIsCancelMulZero`), but not its constructor, so the prover cannot
show that a property or instance holds from its fields. For every Prop-valued
structure or class that the problem mentions (not `And` or `Iff`), whose fields
are propositions independent of each other, `Structures.introLaws` exports the
constructor's type `∀ ps, field₁ → … → fieldₙ → S ps`, proved by the
constructor. The structure laws, the introduction laws and the set laws are
added before `groundUnrepresentable`, so that laws with dependent instance
parameters are instantiated like any premise.

### Case equations

The prover sees a definition as an uninterpreted symbol. For each
non-recursive definition the problem applies and each explicit argument of an
enumeration type (constructors without fields, such as `Bool`),
`Structures.enumerationEquations` instantiates the argument with every
constructor and reduces: `true && y = y`, `false && y = false`,
`!true = false`, proved by `rfl`. Together with the exhaustiveness of the
type (`Bool.eq_false_or_eq_true`), the prover can compute with the
definition. Equations whose reduct still applies a recursor or matcher are
not exported.

### Motive instances

A premise that concludes `P t` for one of its predicate binders
`P : α → Prop` (an eliminator or case split such as
`abs_by_cases : P a → P (-a) → P |a|`) needs a higher-order unifier to find
`P`. Against the goal `|a| * |a| = a * a`, `P |a| ≟ G` is not a pattern
problem. `Instances.motiveInstances` chooses the motive as `induction` or
`cases` would. For a closed subterm `s` of the goal `G` (outside binders) that
is an instance of `t`, it takes `P := fun y => G[s := y]` (`kabstract`). It
also instantiates the binders the match determines and keeps the rest
quantified. The premise's universe parameters are open in the match. The
original premise is kept, and there are at most 4 instances per premise. The
instance is the premise applied, so replay is unchanged.

### Numeral facts

The prover cannot evaluate literals, so `0 < 2` is no consequence of a
problem that mentions `0` and `2`. For the closed numerals of each type
(at most 8 per type), `Structures.numeralFacts` exports the decided
comparisons of each pair: `a ≠ b`, and `a < b` and `a ≤ b` or their
negations. They are proved by `of_decide_eq_true rfl` (or `…_false`), and a
comparison whose decision does not evaluate to a Boolean constant (on `ℝ`,
say) is left out. The evaluation runs under a small heartbeat budget.

### Definition discovery

`IR/Instances.lean` remains the import for the `Instances` API.
`IR/InstanceBinders.lean` defines the source representation and shared
binder analysis. `IR/InstanceUnfolding.lean` handles class operations and
set membership. `IR/DefinitionDiscovery.lean` builds checked equations,
including those under polymorphic premise binders.

`IR/Alignment.lean` defines the alignment context shared across variants. It
discovers equations separately for each variant so that each equation
uses that variant's signature. The wide pass considers polymorphic
premises in addition to the ground observations. Both routes preserve
the order in which equations are discovered.

On the wide route in equations mode, `AlignmentContext.iterate` follows
alignment with [iterative discovery](EXPORT.md#5-facts-over-the-ground-problem).
The worklist in [Discovery.lean](../VampireHammer/IR/Discovery.lean)
uses newly exposed operations to specialize selected premises. Checked
instances, equations and unfolded copies can trigger further matches.

### Definitional facts over the ground problem

The prover does not see definitional unfoldings either. Over the ground facts
(after the instantiation above), `vampire` adds:

* definition alignment and coercion facts
  (`DefinitionAlignment.extend`, `CoercionNormalization.extend`; option
  `vampire.irAlignDefinitions`): expanded copies and defining equations of
  definitions unfolded in the goal or used on only one side, definitional
  inverses. Fact labels are kept so that local facts and premises are told
  apart;
* *instance unfolding equations* (`Instances.instanceUnfoldings`): a class
  operation applied to a concrete instance (not a local instance variable) is
  unfolded one step at instance transparency, and if the result is again a
  class operation, `∀ x̄, op inst x̄ = unfolded` is exported, proved by `rfl`.
  Structural instances become pointwise equations, for example
  `(f ⊔ g) x = f x ⊔ g x` at `Pi.instMax`, or `max a b = a ⊔ b` at a lattice's
  `toMax`. Unfoldings into an implementation (`Nat.add`) and plain renamings
  of the heterogeneous wrappers (`a + b` at `instHAdd` to `Add.add a b`) are
  not exported.

Each variant extends its existing reifier state. The accepted facts,
including the negated goal, form the initial prefix, also after
monomorphization. The reifier freezes the interpretations of declarations
in that prefix and after each accepted addition. An incompatible widening
can allocate a fresh declaration. Each new fact passes the ordinary IR
type and Lean round-trip checks. A failure to render the extended problem
falls back to the original variant. [Alignment regressions](../Tests/IR/IRTranslationTests.lean)

### Sets

By default `Set α` stays an opaque sort, and `x ∈ s` is the membership
predicate, as for any other type: problems about sets stay first-order. The
shared automatic unfolding would otherwise unfold `x ∈ s`, `s ⊆ t` and so on,
because a `Set α` argument counts as higher-order; the
internal option `vampire.opaqueSets` (set by `vampire`) treats it as
first-order data. Premise normalization leaves set-valued terms as written
(`sᶜ` would otherwise unfold to `fun a => ¬ s a`), and an application of a set
to an element that remains, under any head (`s x`, `Set.univ x`), is reified
as `x ∈ …`.

What membership in a set operation means is then no longer definitional for
the prover. *Membership unfolding equations* (`Instances.membershipUnfoldings`)
supply it: for each `x ∈ op ā` in the ground facts, with `op` a set operation
rather than a set variable, `whnf` at default transparency unfolds it to the
first logical connective, and `∀ ā x, (x ∈ op ā) ↔ unfolded` is exported,
proved by `Iff.rfl`: `x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t`, `x ∈ sᶜ ↔ (x ∈ s → False)`,
`x ∈ Set.univ ↔ True`.

The problem-wide unfolding plan (`UnfoldingPlan`) unfolds a definition that
occurs on one side of the problem only (hypotheses and goal versus explicit
premises), where folded it could never meet the other side. A definition that
is reached through a class operation (`Nat.lt` through `<` at `ℕ`) is not
one-sided when some fact uses that operation at a generic instance: once
instantiated, that fact meets the folded symbol. Class abbreviations are never
planned.

A ground opaque sort that is an existing sort family at concrete types (the
goal's `(a b : ℕ) → Decidable (a = b)`, the lemmas' family over `α`) is that
family applied (`Reify.familyInstance?`), rather than a separate sort.

The problem-wide unfolding plan may still open a set operation into a
predicate (`f '' s` into `fun y => ∃ x, …`). An equation with a set on one
side is then reified as an equation of sets, with the predicate on the other
side as `{x | …}` (`Set.ofPred`, definitionally the same term). Whenever the
problem mentions sets, in a statement or in the type of a local,
`Structures.setLaws` adds set extensionality (`Set.ext`) and membership in a
set-builder set (`Set.mem_ofPred_eq`), polymorphic, from Mathlib's
declarations.

With `vampire.irSetsAsPredicates`, sets are exported as predicates `α → Prop`
instead (membership as application, higher-order, searched natively and in
the first-order encoding).

## Datatypes

With `vampire.datatypes`, the recursive inductive types a problem mentions are
declared to Vampire as datatypes (`IR/Datatypes.lean`), which gives it
constructor distinctness and injectivity and structural induction
(`--induction struct`). A type qualifies if it has no indices, is neither
mutual, nested, a structure nor a class, its parameters are types, every
constructor field is independent first-order data, and some constructor is
non-recursive. The first-order dialects render a Vampire `datatype` unit,
`tff(n, datatype, list: [nil, cons]).`, an extension of TPTP that needs a
Vampire build that parses it; destructors are left to Vampire, and the
exhaustiveness axiom, which mentions them, is turned off.

The type's **laws** are facts of role `law`, which are never rendered: its
recursor at a `Prop` motive (proved by `T.rec`), the distinctness of each pair
of constructors (`noConfusion`) and the generated `c.inj`. Replay binds them
as local hypotheses, in monomorphic dialects instantiated at every rendered
ground instance, and only Vampire's datatype rules see them. A
`structural_induction_formula` theory axiom `(φ(c₁) ∧ …) → ∀ x, φ(x)` is proved by
applying an induction law, which determines the motive; each minor premise is
the antecedent's case for its constructor, matched up to the order of bound
variables and the orientation of equations (`VampLean.symmUnify`). NewCNF
clausifies the induction formula and Skolemizes inside its
`cnf_transformation`; the Skolem constants are bound there as at a
`skolemize` step.

Vampire's datatype inferences carry certificates (recorded at inference time
with `--proof_extra replay`): `induction_hyperresolution` prints one
`unifier([subs(fP,[b(X,t),…])])` entry per parent, after which the conclusion
is a propositional consequence of the instantiated parents; the term algebra
rules print the premise literal they act on, `term_algebra_literal(literal(fP,i))`
(and `term_algebra_argument(j)` for generating injectivity). Such a step is
the propositional consequence of its premise and one theory lemma about that
literal: `¬ c x̄ = d ȳ` and `¬ c s̄ = c t̄ ∨ sⱼ = tⱼ` from the laws, and
`c s̄ = c t̄ ∨ s₁ ≠ t₁ ∨ …` by congruence. The distinctness and injectivity
axioms are such lemmas. Equations are first oriented alike across the clauses,
since Vampire's propositional reasoning sees equality up to symmetry. None of
these steps uses `grind`.
For `Nat`, the facts `0 = Nat.zero` and `n + 1 = Nat.succ n` (role
`bridge`, rendered only next to a datatype declaration) connect the
constructors to literals.

A constructor field over a type variable without an inhabitant (`List α` for
an arbitrary `α`) makes the induction formula Skolemize an element of `α`,
which replay cannot interpret without `Nonempty α`; the empty case would need
induction again, so such goals currently fail.

## First-order encoding

A problem that only TH0/TH1 can express is also searched in a first-order
encoding (`vampire.irEncoding`, `IR/Encoding.lean`). Every new symbol has a
Lean meaning:

* a function type used as data is the sort `Arrow(σ, τ)`, interpreted as
  `σ → τ`, and a predicate type is `Pred(σ)`, interpreted as `σ → Prop`
  (TF1 type arguments cannot be `$o`);
* `app : Arrow(T0, T1) × T0 > T1` is `fun f x => f x`, and
  `appP : Pred(T0) × T0 > $o` is `fun p x => p x`;
* `c_k`, a constant applied to fewer arguments than its schema's arity, has
  the meaning of `c` itself, with the axiom `app(…app(c_k x̄, xₖ₊₁)…) = c x̄`;
* a λ is lifted to a constant over its fact's type parameters and its free
  variables, interpreted as the closed Lean λ (`fun T̄ ȳ x => body`), with the
  axiom `app(lam T̄ ȳ, x) = body`;
* `Arrow` and `Pred` get extensionality, proved by `funext`.

A ground problem is encoded into TF0: partial-application constants are
ground instances, and extensionality is stated per instance. A polymorphic
problem is encoded into TF1: partial-application constants keep their
constant's type parameters, and extensionality is one polymorphic axiom
each.

An encoded fact interprets to a term definitionally equal (by β) to its
source, and the new axioms are proved by `rfl` and `funext`, so replay is
unchanged. The native rendering and the encoding race (see Search);
`vampire.irEncodingFirst` puts the encoding first when they run in order.

TF1 cannot use `$o` as a type argument. If ordinary encoding or rendering
fails and the problem uses propositions as data, a bounded fallback
(`Encoding.encodeWithPropSort`) introduces the sort `Truth` for data
positions. The bridges `pack` and `holds` both interpret as the identity
on `Prop`. Lean proves both round trips by reflexivity and checks the
interpretation of every converted input against the original.
See the [proposition encoding tests](../Tests/IR/PropSortEncodingTests.lean).

## Goal handling

`IR/Frontend` can prove a goal directly from the selected premises,
including before introduction when an explicit rule matches the whole
target. The remaining search in `proveMainGoal` has four parts.

1. **Goal preparation.** `GoalPreparation.introduceFirstOrderGoal` introduces
   the goal's binders and applies function extensionality. It consults the
   unfolding plan before opening each property, including properties behind
   aliases. A selected implication can preserve a matching comparison of
   fixed operators. The observational tactics
   (`vampire_export`, `_status`, `_decode`) prepare the goal too, then
   restore the proof state.
2. **Refutation.** The prepared goal is negated and refuted
   (`refuteMainGoal`).
3. **Deferred inhabitants.** If the refutation fails and some ground sort of
   an attempted rendering has no inhabitant evidence, a bounded search
   checks for a proof of emptiness. Before export, `simplifyEmptySources`
   rewrites quantifiers over proven empty domains. Rendering also drops
   vacuous universal axioms exposed by specialization. Failure to find a
   witness alone never establishes emptiness. If `vampire.deferInhabitants`
   is set, `Replay.assumptionCandidates` excludes known empty sorts and
   `EmptyDomains.assume` introduces inhabitants for up to four others, and
   the refutation is retried. The empty case is then discharged
   (`EmptyDomains.discharge`), and each remaining branch is proved
   recursively. Up to depth 4.
4. **Decomposition.** With `vampire.decomposeGoals` enabled, the tactic can
   split the goal into constructor fields (`GoalDecomposition.split?`) or
   apply an `@[ext]` lemma (`extensionality?`) and prove each branch
   recursively, up to depth 2. This can race the main attempt when parallel
   workers are available. Sequential search tries it after refutation fails.

When the domain is empty, `EmptyDomains` can prove equality between any
two ordinary functions on it by function extensionality. For a
function-valued collection with an `EmptyCollection` instance it rewrites
the function to `∅`, which lets library lemmas about empty collections
apply. Otherwise it uses `fun y => (empty y).elim`. Thus `P f` and
`P g` can become the same statement. The instance lookup is cached by
type within the simplification and shares a bounded heartbeat allowance.
A term of a type that has a single value once the domain is empty (a `Unique`
instance: `List α`, `Option α`, `Finset α`) is rewritten to `default`, so `l`
and `[]` meet. An empty subtype `{x // q x}` (`↥s`) gives `q x = False`, and
an empty type `T` gives `Nonempty T = False`. Emptiness propagates through
structure fields and backwards through local functions: with `f : α → β`
and `β` empty, `α` is empty too. The emptiness equations alone are tried
first; the canonical rewriting and the full simp set follow only if they
leave the goal open. The `IsEmpty` instances never reach the hammer, since
their law `∀ x, False` contradicts its nonempty sorts.

In the derived goals of steps 3 and 4, hints that no longer elaborate are
skipped (`Request.lenient`): simplifying the case of an empty type can clear
a hypothesis that a hint names. If a fallback fails, the original failure is
reported, and the fallback's failure is traced.

Sorts may live in any universe, including `Prop`. The reifier maps a proof
type used as a domain (`a : True`) to a sort, and a binder over it to a
quantifier. Replay's CNF transport treats such a binder as a variable, not as
an antecedent, because the binder count comes from the certificate.

Not yet ported from the `vampire` tactic: the direct-proof shortcut, the
portfolio of export variants and the proof cache.

## Search

`refuteMainGoal` first tries the direct proof (`vampire.directProof`,
`Export/DirectProof`): easy goals are closed from the selected facts without
calling Vampire. Otherwise it searches every rendering: the native one and,
for a ground higher-order problem, the first-order encoding. With more than
one processor and `vampire.parallel`, the renderings race (`raceMeta`): the
first-order attempt gets all processors but one for Vampire's portfolio, the
higher-order attempt one, and the first proof that replays stops the others
(and kills their processes). With one processor they run in order.

`vampire` keeps a process-local cache of completed proofs (`IR/Cache`,
`vampire.cache`, at most 64). The key is the goal closed over its local
context (without the declaration's own auxiliary local), the universe
parameters, the call as written and the non-default `vampire` options. A hit
is type-checked before use. Parallel elaboration of theorems can run two equal
calls before either is stored, so the cache mostly helps re-elaboration after
an edit.

The `vampire` tactic's staged search, slicing and SAT precheck are not ported:
they schedule its routes, which the race replaces.

## Running Vampire

Both routes run Vampire through `ProcessRunner.runProcess`: the problem goes
to stdin, Lean's cancellation stops the search, and a wall-clock deadline (the
time limit plus 5 s or 25 %, none for an unlimited search) guards against a
prover that never returns. Vampire's portfolio has been seen to hang with a
worker blocked on a futex. At the deadline the process and its portfolio
workers are killed, and the output reads as SZS status `Timeout`.
`vampire` uses Vampire's portfolio for first-order problems, with the replay
options forced in every worker.

## Replay

`IR/Replay` rebuilds the decoded proof with the inference handlers of
`Backend` (`Backend.reconstruct`).

* **Local signature.** Every rendered sort and symbol becomes a local variable
  named by its TPTP name, and every used fact a local hypothesis. Handlers see
  opaque symbols, and certificate terms (unifiers) resolve through the name
  table. A polymorphic symbol has type `∀ (T : NonemptyType), …`, so TF1/TH1
  type application is ordinary application. At the end, the closed refutation
  is applied to the real meanings and the fact proofs, and the kernel checks
  that application.
* **Nonempty types.** Vampire assumes every type is nonempty. For example, it
  Skolemizes `∀ T (l : list T), ∃ x : T, …` to `sK : ∀ T, list T → T`, which
  does not exist for an empty `T`. IR types are therefore interpreted as
  `NonemptyType`s: type parameters are `(X : NonemptyType)` with occurrences
  `X.type`, and sorts are `NonemptyType`-valued locals. A sort counts as
  nonempty if a `Nonempty` instance can be synthesized, a hint gives an
  element, or an element can be built from the local context or the
  problem's own rendered symbols (such as `@Prod.mk (α → β) Nat` with a
  local `f : α → β`), also through functions. For a polymorphic sort
  constructor whose instance requires an `Inhabited` parameter, replay can
  derive that dictionary from the parameter's `NonemptyType` proof.
  A bundled carrier may reach replay in the normalized form
  `{x // s.contains x}` even though Lean registered the instance at `↥s`.
  Replay tries the coerced sorts of up to eight local data values occurring
  in the original or reduced type. Lean must check that the carrier is
  definitionally equal to the interpreted sort and that the recovered
  proof establishes `Nonempty` of that sort. A registered `Inhabited`
  instance can supply this proof through typeclass synthesis. Carriers
  with a `One` instance, such as a subgroup, can also supply `1`. A
  genuinely empty subtype can still block replay.
  Each sort gets its own search
  budget. Any other sort, such as a class
  type `HAppend(T0, T1, T2)` from an instance argument, becomes a plain
  `Type`-valued local. Replay never assumes such a sort is inhabited; a proof
  that needs it declines.
* **Sort elements.** A handler that instantiates an erased variable (one that
  occurs only in a deleted literal) needs an element of its sort. Every
  ground nonempty sort, and every proposition used as a sort that has a proof
  (`trivial`, or a hypothesis), gets a local `vampireInhabitant_<sort>` in the
  signature, bound at the boundary to `Classical.choice` of the instance or to
  the proof. The handlers look these up by name.
* **Higher-order symbols.** Besides Skolem functions and difference
  witnesses, replay binds quantifier witnesses (`quantifierWitness P` for a
  parent literal `∃ x, P x`, abstracted over its dependencies or printed
  dependency terms), choice operators and difference operators introduced by
  axioms (`higherOrderChoiceValue`, `higherOrderDifferenceValue`). A choice
  instance for an input symbol (`--choice_reasoning`) uses that symbol's
  definition, which Vampire deletes without citing it, so such proofs bind
  every fact. `T.type` is nonempty by an instance
  (`Backend.instNonemptyNonemptyTypeType`), so the shared handlers synthesize
  `Nonempty` over IR sorts.
* **Polarity flipping.** `consistent_polarity_flipping` replaces predicates
  `p` by `¬p` but keeps printing `p`. The flipped predicates are read off the
  flipping steps (a literal that changes sign marks its head), and from the
  first flipping step on, `p` is a folded `let` of `fun x̄ => ¬ p x̄`.
* **Certificate terms.** Sort names in certificates resolve to the sort
  locals, through a name table built from the sort entries (the sort boundary
  also holds the `vampireInhabitant_*` elements). In TH0 certificates, a λ's
  binder type may name a sort (`^[Y0 : t0_i > $o]: a`); a `T : NonemptyType`
  sort denotes `T.type`.
* **Equation orientation.** Vampire orients equations, also under binders
  (`fool_elimination` turns `P (λx. x = c)` into `P (λy. c = y) = $true`). The
  `grind` fallback retries with `simp_all only [eq_comm, …]`, which orients
  both sides the same way.
* **Monomorphic type arguments.** In TF0/TH0, `List α` is one sort, and `α`
  is rendered only if it occurs on its own. Replay's resolver therefore does
  not interpret type arguments (`Resolver.typeArgs`), which would need `α`.
* **Skolem functions.** A Skolem function is bound by `let` at its `skolemize`
  step. Replay first tries `Classical.epsilon` on the existential
  predicate in its original scope. The local function abstracts the
  surrounding variables and requires a nonempty result sort. Replay
  checks the instantiated conclusion and can fall back to
  `Classical.choose` on a prenexed parent. See the
  [epsilon tests](../Tests/Backend/SkolemEpsilonTests.lean).
  Its type is inferred from the parent: the enclosing universal variables (type parameters first)
  are its arguments, and the existential variable's type is its codomain.
  Vampire's declaration only serves as a cross-check. In a higher-order
  proof the formula can apply `sK` to `X1` then `X0` even when the
  annotation lists `X0` then `X1`. Replay binds `sK` in the order used by
  the formula. The handler checks that the lambda applies the same witness
  to each binder exactly once and that the resulting proof establishes
  the displayed conclusion. See the [permutation tests](../Tests/Backend/SkolemPermutationTests.lean).
* **Difference witnesses.** With its default, Vampire gives up on
  higher-order goals that need function extensionality; such a search is
  retried with `--func_ext abstraction` (not the default, because of the
  certificate gap below). Its `negative_extensionality` step introduces `sK`
  with `f sK ≠ g sK`, bound by `let` to `differenceWitness f g`, abstracted
  over the parent variables it depends on. The `Nonempty` instance of the
  domain is the sort's `NonemptyType` property.
* **Source facts.** A universe-polymorphic source lemma is instantiated so
  that its type parameters live in `Type`, and receives its nonempty type
  arguments as `X.type`. Type parameters of local hypotheses must already be
  in `Type`.
* **Polymorphic instantiation in handlers.** `Backend/Instantiation` used to
  assume non-dependent (TF0) telescopes. A dependent binder now gets a
  metavariable that unification with the unifier's values assigns. An erased
  variable falls back to any `Nonempty` instance. TF0 telescopes behave as
  before.
* **Definitions.** A symbol from formula naming, general splitting,
  inequality splitting, an equality proxy or a function definition is bound
  by `let` at its definition step, to the formula it names. The value is read
  off the definition (`∀ x̄, φ ∨ ¬ sP(x̄)` or its positive spelling, `↔`, `=`,
  or `¬ sP(t)` for `· ≠ t`) and abstracted over the symbol's type and term
  arguments, so polymorphic definitions get `sP : ∀ X : NonemptyType, …`.
  The backend's definition and folding handlers prove the definition steps.
  `vampire.irNaming` sets Vampire's naming threshold (default `8`), and
  `vampire.irOptions` passes extra Vampire options.
* **AVATAR.** The decoder declares the split atoms, which Vampire leaves
  undeclared, as propositions. It reads quantified A-clauses
  `(! [X̄] : C) | ~spl` as `! [X̄] : (C | ~spl)`, records each definition's
  component binders for `arg(definition, X)` references, and collapses the
  untyped `cnf` SAT trail into the final `avatar_sat_refutation` step.
  Replay binds each split atom to its component (`spl ↔ component`), and
  ordinary rules may unfold it. The trail goes to the backend as a checked
  hint. AVATAR is on for monomorphic first-order problems. It stays off for
  polymorphic ones, because a component over a type variable would put a type
  quantifier inside a formula, outside rank 1. Higher-order problems use
  `--avatar off`.
* **Proposition sorts.** A proposition used as a sort (the proofs of
  `s.Nonempty` that `Nat.find` takes) needs a proof in the context to be
  nonempty. Besides local values and their applications, replay unfolds the
  proposition and proves an existential from a candidate witness and a proof
  of its instance, and a conjunction from its parts (depth 2).
* **FOOL.** On the replay route `ite` is a built-in again. The local
  signature interprets it as `Bool.ite'`, which needs no `Decidable`
  instance and is what the backend's FOOL handlers expect. At the fact
  boundary, the source's `@ite α c inst a b` is rewritten to `ite' c a b`
  (`ite_eq_ite'`, applied by `simp` to both the source and the expected
  statement). Vampire's `fool_ite_definition` names `fun x̄ => ite c l r` from
  the definition's two complementary branches. `fool_formula_definition`
  names `φ` from `φ ⇔ ($true = bG(x̄))`; the backend's definition handler
  proves it via `True = φ ↔ φ`. FOOL elimination, paramodulation and the
  exhaustiveness and distinctness axioms use the existing handlers.
* **Strict tactic scripts.** Backend handlers run their tactic scripts
  through `runTacticStrict`, which turns off elaboration error recovery.
  Before, an `exact` alternative inside `first | …` that failed to elaborate
  was logged and replaced by `sorry`, so `first` stopped there and the
  handler returned a proof depending on `sorryAx`. `vampire` also refuses
  to close a goal with a proof containing `sorry`.
Current limits of `vampire`: no AVATAR for polymorphic or higher-order
problems. A step that uses an unbound prover symbol fails with
its rule name. Conditionals stay atoms on this route
(`ReifyConfig.iteBuiltin := false`), because the local signature cannot
re-synthesize the source's `Decidable` instance.

## Status

The former lean-auto route (the `vampire` tactic built on lean-auto's
monomorphization, reification and `Lam2DAAF` import) has been removed, and
the IR route is the `vampire` tactic. Its options keep their `vampire.ir…`
names.

Open issues:

* No end-to-end test for choice and difference operators introduced by
  axioms (`--func_ext axiom`): Vampire finds no proof of small examples in
  that mode (even `(∀ x, f x = g x) → p f → p g` within 10 s). Their bindings
  use the same Backend values as before, whose unit tests cover them.
* Sorts that are not known to be nonempty (plain locals in replay) make any
  step that needs their inhabitation decline. Measured over the comparison
  corpus and the IR tests, the remaining ones are bare type variables (`α`
  with no evidence, which may be empty: deferred inhabitants assume them),
  `Empty`, and class types under type parameters in TF1/TH1
  (`HAppend T0 T1 T2`), which have no instance at every type. Instance
  specialization would remove the latter. No failing call is currently due to
  one of them.
* Instance arguments make terms large and turn class types into sorts. A
  policy is still to be designed. One candidate is specializing a constant
  together with its instance arguments into one polymorphic atom.
* **Vampire bug (left open):** a non-ground `negative_extensionality` step,
  whose witness depends on clause variables, is printed without its
  certificate (`inference(negative_extensionality,[],[f21])`); a ground one
  carries `new_symbols(skolem,[sK0])` and `extensionality_witness(…)`. Replay
  then cannot bind the witness. Example: proving
  `mk f hf = mk g hg` from `f = g` for a structure with a proof field.
* Vampire's internal higher-order symbols (`db0`, `vLAM`) are declared in
  proofs. Replay rejects a step that uses one; so far none has.
* **TODO (temporary workaround):** Vampire currently prints a polymorphic
  step's `$tType` binders after term binders whose types mention them, as in
  `! [X1 : l(X0), X0 : $tType, X2 : l(X0)] : …`. The decoder hoists every
  `$tType` binder of the leading `∀` prefix into the step's type parameters
  (`peelTypeParams` in `IR/Proof/Decode.lean`). Vampire's proof printing is
  expected to change to print type binders first; then remove the hoisting
  and accept only leading type binders.
* **TODO (temporary workaround):** Vampire prints FOOL's `$true`/`$false`
  bare in certificate terms (`b(X0,$false)`), which is not a TPTP general
  term. The vendored parser accepts a bare defined constant there and reads
  it as `$fot($true)` (`vendor/tptp_parser/cparser/parser.y`), and
  `Backend/Metadata` turns that into the atom `$true`. Remove this once
  Vampire wraps these terms.
* `fool_elimination` currently falls back to `grind` on the IR route when the
  eliminated symbol's orientation differs from the parent's. The fallback
  succeeds, but a direct transport would be cheaper.
* Vampire can print negation as a higher-order argument, as in
  `f @ ~ @ x`. The bundled parser reads this as `(f @ (~)) @ x`.
  It also accepts `$fot($ite(...))` in certificate annotations whose
  conditional contains a TFF formula. The decoder and Lean replay still
  check the resulting proof steps. [Parser regressions](../Tests/IR/IRProofDecodeTests.lean)
* Connective grouping follows the former lean-auto decoder: unparenthesized chains
  are right-associated in formula steps, while `|` chains stay left-nested in
  the clause phase. Parentheses are kept (`Raw.chain`).
