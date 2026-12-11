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
`vampire only` without a list uses none. In this mode, Lean proof replay and
empty-domain reasoning retain local data and proof dependencies of the goal,
local data and selected facts. Declared `[Nonempty α]` instances can supply
data witnesses. Supply other local proofs or `Nonempty` witnesses explicitly.

Any `(name := value)` sets the option `vampire.name` for the call; the value
is a number, a string, or `true`/`false`, as the option requires.

`vampire_export`, `vampire_status` and `vampire_decode` take the same
arguments. They log the TPTP problem, Vampire's SZS status, and the
decoded and validated proof, respectively, without closing the goal.

Set `trace.vampire.routes` to see the assertions each search received,
the local hypotheses that were omitted or contain opaque terms, the Lean
statements of specialized lemmas, and the stage where a route failed.
Set `vampire.outputPath` to keep the TPTP input and Vampire's output.

## Options

| Option | Default | Description |
| --- | --- | --- |
| `vampire.alignInstantiatedDefinitions` | `true` | After monomorphization, expand definitions that were unfolded in the goal or occur on only one side of the problem in every instantiated fact, and add their instantiated defining equations |
| `vampire.alignNestedDefinitions` | `true` | Align logical definitions nested in the goal with the same definitions in selected facts |
| `vampire.attributeLemmaLimit` | `24` | Maximum automatically selected simp/grind/rewrite-index theorem instances |
| `vampire.attributeLemmaRounds` | `2` | Bounded rounds of premise discovery at newly exposed terms (at most four) |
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
| `vampire.decompositionProcessors` | `50` | With `parallel`, a goal the decomposition can split races it against the main attempt from the start. The decomposition gets this percentage of the processors first (rounded up), and the main attempt the rest (at least one). Both may use the whole `timeLimit`. |
| `vampire.decompositionReserve` | `30` | In sequential search with a finite `timeLimit`, percentage of the search budget held back from the main attempt when the goal can be decomposed. The branches get the reserve and the main attempt's unspent time, divided equally among those still to prove. |
| `vampire.deferInhabitants` | `true` | Assume `Nonempty α` for a type variable without inhabitant and discharge the assumption only if the proof uses it |
| `vampire.definitionLemmas` | `false` | Include compiler-generated defining equations in bounded premise discovery |
| `vampire.definitionalInverses` | `true` | Within wide definition alignment, export Lean-checked inverse equations for observed unary functions and injectivity facts for eligible constructor projections |
| `vampire.diagnosticCase` | `""` | Case identity attached to durable diagnostic events in batched benchmarks |
| `vampire.directProof` | `true` | Try to close the goal from the selected facts without translation before calling Vampire |
| `vampire.directProofHeartbeats` | `2000` | Shared heartbeat allowance for optional direct proof attempts (0 disables them) |
| `vampire.executable` | `""` | Path to the Vampire executable (empty: the package-built Vampire, else `vampire` on PATH) |
| `vampire.exposeGoalBinders` | `true` | Expose definitionally hidden universal binders before negating the goal |
| `vampire.extLemmas` | `true` | Select `@[ext]` theorems at the types of the problem's equations, instantiated at their sides |
| `vampire.grindMaxHeartbeats` | `100000` | Heartbeat limit (in thousands) for each `grind` fallback step; 0 uses only the enclosing limit |
| `vampire.instanceDefinitions` | `true` | Add the defining equivalence of proposition-valued class operations whose instance is declared in the current module and reduces to a logical formula |
| `vampire.irAlignDefinitions` | `true` | Enable the post-translation alignment pass over ground facts, including applicable equation, unfolding, coercion, and inverse facts |
| `vampire.irAlternativeAttempt` | `true` | vampire with irInstances, when a selected fact is polymorphic over a class instance: also search the goal's export in the other irInstanceMode ("monomorphize" behind the default "equations", and the reverse), racing the other renderings in parallel mode and after they fail otherwise |
| `vampire.irAlternativeShare` | `30` | vampire with irAlternativeAttempt in sequential mode: percentage of the search budget the other renderings leave for the alternative instance mode's export |
| `vampire.irEncoding` | `true` | vampire: also search a ground higher-order problem in its first-order (TF0) encoding |
| `vampire.irEncodingFirst` | `false` | vampire: try the first-order encoding of a higher-order problem before the native rendering |
| `vampire.irGroundingMode` | `"worklist"` | Ground dependent premises with a relevance worklist, the original two passes (`"current"`), or those passes repeated (`"extra"`) |
| `vampire.irGroundingRetryLimit` | `128` | Maximum worklist premise revisits after the first pass |
| `vampire.irGroundUniverses` | `false` | vampire: make a problem whose sorts span several universes ground before the search, instead of searching it in universe-free TF1 and making the proof ground afterwards |
| `vampire.irProofDirectedGrounding` | `true` | Briefly reprove a polymorphic refutation with grounded facts when its universes differ or replay lacks sort inhabitants |
| `vampire.irEraseInstanceSorts` | `false` | With irInstanceMode "equations": sorts do not depend on instances (`@MulAction G α inst` is the sort `MulAction(G, α)`), so facts over dependent instance binders stay polymorphic; replay recovers each instance from the symbols' recorded instance terms or by unification within its step |
| `vampire.irGuardedCarriers` | `true` | On the wide route, rewrite supported indexed quantifiers to guarded natural numbers or padded packed carriers |
| `vampire.irGuardedSections` | `true` | Represent supported dependent functions and predicates on them using guarded sections of packed fibers |
| `vampire.irIndexedInversion` | `true` | Export checked constructor exhaustiveness at observed indexed types and pass constructor witnesses to replay |
| `vampire.irInstanceMode` | `"equations"` | vampire with irInstances: "monomorphize" instantiates facts with instance arguments where they meet the problem and specializes constants to their ground instances; "equations" keeps facts polymorphic and exports the definitional equalities between instance terms (proved by rfl) |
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
| `vampire.portfolioCores` | `0` | Maximum workers per portfolio (0 fills its processor allocation); parallel search gives each HO attempt one processor and divides the rest between direct and split searches |
| `vampire.rewriteIndexLemmas` | `true` | Also select equations and equivalences from the whole environment whose side matches a problem term (the index of `rw?`), not only attributed ones |
| `vampire.rewriteIndexLemmasPerTerm` | `6` | Maximum rewrite-index candidates tried per problem term, the ones sharing most symbols with the problem first |
| `vampire.routedSlices` | `true` | In sequential search with a finite `timeLimit`, time-slice a problem with both higher- and first-order renderings: native HO gets `sliceHoFirst` percent first, FO gets `sliceFo` percent plus what HO left unspent, and HO searches again with extensionality by abstraction and the rest only if FO ended early (a finite model, `GaveUp` or another failure, not a timeout) |
| `vampire.projectionDefinitions` | `true` | Add defining equations for structure projections and expose subtype data equality on wide routes when its projection computes |
| `vampire.relativizeSubtypes` | `true` | Relativize quantifiers over subtypes to their base type |
| `vampire.satLratReplayLimit` | `4096` | SAT trail node budget for checked LRAT reflection (0 disables it) |
| `vampire.satReplayLimit` | `96` | SAT replay node budget before falling back to bv_decide (0 disables replay) |
| `vampire.siblingLemmaLimit` | `16` | Maximum automatically selected sibling theorem instances |
| `vampire.siblingLemmas` | `false` | Select plain environment theorems whose statements mention propositions of the source problem |
| `vampire.sliceFo` | `80` | Percentage of the search budget for the FO slice of `routedSlices` (plus unspent time of the first HO slice) |
| `vampire.sliceHoFirst` | `20` | Percentage of the search budget for the first native HO slice of `routedSlices` |
| `vampire.structural` | `true` | reconstruct preprocessing steps and AVATAR splits structurally before falling back to the simp-based tactics |
| `vampire.suggestedLemmas` | `0` | Maximum theorems taken from Lean's library-suggestion engine (0 disables) |
| `vampire.tacticOracleHeartbeats` | `20000` | Heartbeats (as for maxHeartbeats) for one tactic oracle attempt |
| `vampire.tacticOracleLimit` | `12` | Maximum facts added by tactic oracles |
| `vampire.tacticOracles` | `true` | Add facts proved by `positivity` (`0 < t`, `0 ≤ t`, `t ≠ 0`) and `norm_num` (closed numeral propositions) about the problem's terms, when those tactics exist |
| `vampire.timeLimit` | `10` | External proof-search allowance in seconds, per attempt in parallel mode and shared by all searches of a call in sequential mode, measured as Vampire run time (0 means unlimited; `routedSlices` and `decompositionReserve` require a positive budget) |
| `vampire.focusedSearch` | `true` | Try local and specialized premises first, with at most one second of the search budget. Skip this pass when at most one second is left. Time it leaves unspent stays with the wider search. |
| `vampire.unfoldMode` | `"grind"` | How definitions reach the prover. `plan`: decide once per problem which definitions to unfold and unfold them in every fact (`VampireHammer.UnfoldingPlan`; with `vampire.unfoldingPlan false`, within each fact separately). `grind`: as `grind` does, unfold only `[reducible]` definitions, in every fact; every other definition stays folded and the prover gets Lean's equation lemmas (`getEqnsFor?`) of the definitions the problem applies |
| `vampire.unfoldingPlan` | `true` | With `vampire.unfoldMode "plan"`: decide once per problem which definitions to unfold and unfold them in every fact (see `VampireHammer.UnfoldingPlan`), instead of within each fact separately |
| `vampire.use_portfolio` | `true` | Use Vampire portfolio mode, for first- and higher-order problems |

## Diagnosing definition alignment

`vampire.definitionalInverses` is enabled by default. On the wide route,
when `vampire.irAlignDefinitions` is enabled, it adds equations of the
form `∀ x, g (f x) = x` for unary functions found in the instantiated
problem when Lean checks the composition by definitional equality. It also
adds checked injectivity facts when a function is definitionally equal to
the sole field projection of a non-class structure.
`vampire.irAlignDefinitions` controls the entire alignment pass over ground
facts, including the equation and coercion stages that have their own settings.

To compare the inverse and projection-injectivity stage for one example,
keep the selected premises and other options identical across both runs.
This example runs the wide Vampire search with a fresh query.

```lean
set_option vampire.directProof false in
set_option vampire.cache false in
set_option vampire.focusedSearch false in
set_option vampire.definitionalInverses false in
example (xs : List Nat) : xs.reverse.reverse = xs := by
  vampire only [List.reverse_reverse]
```

For controlled timings, see the [fixed-premise evaluation guide](../Tests/testdata/fixed-premises/README.md).

## Internal options

Set by the tactic itself; listed for completeness.

| Option | Default | Description |
| --- | --- | --- |
| `vampire.foldedDefinitions` | `""` | Internal: definitions concluded by the explicit premises of the current query |
| `vampire.goalDefinitions` | `""` | Internal: definitions unfolded while introducing the current goal |
| `vampire.onlyFacts` | `false` | Internal: restrict vampire only to selected source facts |
| `vampire.opaqueSets` | `false` | Internal (set by vampire): a `Set α` argument is first-order data, not a predicate, so its applications are not unfolded |
