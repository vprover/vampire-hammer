# VampireHammer options and defaults

## Tactics

```lean
vampire [h₁, h₂, lemma]          -- prove the goal
vampire                          -- all local hypotheses, as `vampire [*]`
vampire only [h₁, h₂]            -- only the supplied facts (`vampire.onlyFacts`)
vampire [*] (unfold := [f])      -- unfold `f` throughout the premises
vampire [*] (defeq := [f])       -- add the definitional equations of `f`
vampire [h] (timeLimit := 20)    -- set `vampire.timeLimit` for this call
```

A fact list contains terms (local hypotheses, global theorems, `Nonempty α`
or `Inhabited α` terms as inhabitants, and other terms as data hints) and `*`
for all local hypotheses. Without a list, all local hypotheses are used;
`vampire only` without a list uses none.

Any `(name := value)` sets the option `vampire.name` for the call; the value
is a number, a string, or `true`/`false`, as the option requires.

`vampire_export`, `vampire_status` and `vampire_decode` take the same
arguments. They log the TPTP problem, Vampire's SZS status, and the
decoded and validated proof, respectively, without closing the goal.

Set `trace.vampire` for diagnostics and `vampire.outputPath` to keep the
TPTP input and Vampire's output.

## Options

| Option | Default | Description |
| --- | --- | --- |
| `vampire.alignInstantiatedDefinitions` | `true` | After monomorphization, expand definitions that were unfolded in the goal or occur on only one side of the problem in every instantiated fact, and add their instantiated defining equations |
| `vampire.alignNestedDefinitions` | `true` | Align logical definitions nested in the goal with the same definitions in selected facts |
| `vampire.attributeLemmaLimit` | `16` | Maximum automatically selected simp/grind theorem instances |
| `vampire.attributeLemmaRounds` | `1` | Bounded rounds of premise discovery at newly exposed terms (at most four) |
| `vampire.attributeLemmas` | `true` | Select relevant simp and grind theorem instances for the TF0 problem |
| `vampire.autoUnfold` | `true` | Unfold definitions whose applications require higher-order TF0 arguments |
| `vampire.autoUnfoldLimit` | `32` | Maximum automatic definition expansions per source fact |
| `vampire.cache` | `true` | Reuse completed kernel-checked Lean proofs from a bounded in-memory cache in this Lean process |
| `vampire.coercionBridges` | `true` | Relate coerced bundled maps to the plain functions of the problem (from bundled-map hints and `@[simp]` coercion lemmas) |
| `vampire.coercionLaws` | `true` | Add extensionality and coercion injectivity for each bundled coercion of the problem |
| `vampire.datatypes` | `true` | Race an extra first-order search that declares the recursive inductive types the problem mentions as Vampire datatypes, with structural induction (needs a Vampire build that parses TPTP `datatype` units; otherwise that search fails and the others proceed) |
| `vampire.dataWitnessHeartbeats` | `4000` | Shared heartbeat allowance for optional data-witness instantiation (0 disables it) |
| `vampire.dataWitnesses` | `true` | Instantiate data arguments of explicit premises with non-proposition hints and local data |
| `vampire.decomposeGoals` | `true` | Try bounded constructor and extensionality decomposition after the original export attempt |
| `vampire.decompositionGoalLimit` | `8` | Maximum generated subgoals in structural goal preparation |
| `vampire.deferInhabitants` | `true` | Assume `Nonempty α` for a type variable without inhabitant and discharge the assumption only if the proof uses it |
| `vampire.definitionLemmas` | `false` | Include compiler-generated defining equations in bounded premise discovery |
| `vampire.definitionalInverses` | `true` | Add `∀ x, g (f x) = x` for unary functions of the instantiated problem that are inverse by definitional unfolding |
| `vampire.diagnosticCase` | `""` | Case identity attached to durable diagnostic events in batched benchmarks |
| `vampire.directProof` | `true` | Try to close the goal from the selected facts without translation before calling Vampire |
| `vampire.directProofHeartbeats` | `2000` | Shared heartbeat allowance for optional direct proof attempts (0 disables them) |
| `vampire.executable` | `""` | Path to the Vampire executable (empty: the package-built Vampire, else `vampire` on PATH) |
| `vampire.exposeGoalBinders` | `true` | Expose definitionally hidden universal binders before negating the goal |
| `vampire.grindMaxHeartbeats` | `100000` | Heartbeat limit (in thousands) for each `grind` fallback step; 0 uses only the enclosing limit |
| `vampire.instanceDefinitions` | `true` | Add the defining equivalence of proposition-valued class operations whose instance is declared in the current module and reduces to a logical formula |
| `vampire.irAlignDefinitions` | `true` | vampire: add definition alignment and coercion facts over the ground facts (expanded copies, defining equations, definitional inverses) |
| `vampire.irEncoding` | `true` | vampire: also search a ground higher-order problem in its first-order (TF0) encoding |
| `vampire.irEncodingFirst` | `false` | vampire: try the first-order encoding of a higher-order problem before the native rendering |
| `vampire.irGroundUniverses` | `false` | vampire: make a problem whose sorts span several universes ground before the search, instead of searching it in universe-free TF1 and making the proof ground afterwards |
| `vampire.irInstanceMode` | `"equations"` | vampire with irInstances: "equations" keeps facts polymorphic and exports the definitional equalities between instance terms (proved by rfl); "monomorphize" instantiates facts with instance arguments where they meet the problem and specializes constants to their ground instances |
| `vampire.irInstances` | `true` | vampire: monomorphize facts with instance arguments where they meet the problem, canonicalize instances, and specialize constants to their ground instance arguments |
| `vampire.irNaming` | `8` | Vampire's formula-naming threshold for `vampire` (0 disables naming) |
| `vampire.irOptions` | `""` | Additional Vampire options for `vampire`, separated by spaces |
| `vampire.irSetsAsPredicates` | `false` | vampire: export sets as predicates `α → Prop` (membership as application, higher-order) instead of an opaque sort `Set α` with a membership predicate |
| `vampire.lawInstances` | `true` | Discover Std law instances for source operations and add their laws as facts |
| `vampire.normalizeCoercions` | `true` | Add copies of instantiated facts whose coercions are in simp normal form |
| `vampire.normalizeProofArguments` | `true` | Reduce definitionally redundant proof arguments and reflexive equality transports |
| `vampire.objectLaws` | `false` | Instantiate object-quantified local laws at the problem's objects (experimental) |
| `vampire.outputPath` | `""` | If set, save the TPTP input here and raw Vampire output beside it |
| `vampire.parallel` | `true` | Race native HO and checked FO search after shared monomorphization, and concurrently try goal decomposition when enabled; overrides routedSlices |
| `vampire.portfolioCores` | `0` | Maximum workers per FO portfolio (0 fills its processor allocation); parallel search reserves one processor for HO and divides processors between direct and split searches |
| `vampire.projectionDefinitions` | `true` | Add the defining equations of structure projections applied to definitions whose body is a structure literal |
| `vampire.relativizeSubtypes` | `true` | Relativize quantifiers over subtypes to their base type |
| `vampire.satLratReplayLimit` | `4096` | SAT trail node budget for checked LRAT reflection (0 disables it) |
| `vampire.satReplayLimit` | `96` | SAT replay node budget before falling back to bv_decide (0 disables replay) |
| `vampire.siblingLemmaLimit` | `16` | Maximum automatically selected sibling theorem instances |
| `vampire.siblingLemmas` | `false` | Select plain environment theorems whose statements mention propositions of the source problem |
| `vampire.structural` | `true` | reconstruct preprocessing steps and AVATAR splits structurally before falling back to the simp-based tactics |
| `vampire.suggestedLemmas` | `0` | Maximum theorems taken from Lean's library-suggestion engine (0 disables) |
| `vampire.timeLimit` | `10` | External proof-search allowance in seconds, per attempt in parallel mode and shared in sequential mode (0 means unlimited; sequential routedSlices requires a positive budget) |
| `vampire.unfoldingPlan` | `true` | Decide once per problem which definitions to unfold and unfold them in every fact (see `VampireHammer.UnfoldingPlan`), instead of within each fact separately |
| `vampire.use_portfolio` | `true` | Use Vampire portfolio mode for first-order problems |

## Internal options

Set by the tactic itself; listed for completeness.

| Option | Default | Description |
| --- | --- | --- |
| `vampire.foldedDefinitions` | `""` | Internal: definitions concluded by the explicit premises of the current query |
| `vampire.goalDefinitions` | `""` | Internal: definitions unfolded while introducing the current goal |
| `vampire.onlyFacts` | `false` | Internal: restrict vampire only to selected source facts |
| `vampire.opaqueSets` | `false` | Internal (set by vampire): a `Set α` argument is first-order data, not a predicate, so its applications are not unfolded |
