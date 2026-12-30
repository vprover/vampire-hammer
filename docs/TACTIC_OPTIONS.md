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
A selected structure value can provide a witness through one of its data
fields. For example, `vampire only [h, w]` can use `w.point : α` when
replay needs an element of `α`.

Any `(name := value)` sets the option `vampire.name` for the call; the value
is a number, a string, or `true`/`false`, as the option requires.

`vampire_export`, `vampire_status` and `vampire_decode` take the same
syntax and leave the goal open. `vampire_export` prints the wide export
and available variants. `vampire_status` reports the SZS status and can
retry with datatype support. `vampire_decode` decodes and validates a
refutation and reports the step and symbol counts. It does not replay the proof.

The two solver diagnostics use a 10-second limit per invocation and their
own solver arguments. To inspect the searches that `vampire` actually runs
with your time limit and portfolio settings, use `trace.vampire.routes`
and disable the proof cache.

When `vampire` fails, its error summarizes the stage and outcome of the
attempted routes. A Lean heartbeat limit reached during preprocessing names
the stage and indicates Lean's `maxHeartbeats` limit. A Vampire search
timeout reports its SZS status and, when available, the search allowance
for that attempt. `Satisfiable` and `CounterSatisfiable` indicate a model of
the exported problem.
If every Vampire search returns a model, the Lean statement may fail under its
hypotheses, or the export may be too weak. Try constructing a Lean
counterexample and use `vampire_export` with the same arguments to check
for missing hypotheses or defining equations.
When Vampire reports a refutation, the error can distinguish proof decoding,
validation, and Lean replay failures.

Set `trace.vampire.routes` to see the assertions each search received,
the local hypotheses that were omitted or contain opaque terms, the Lean
statements of specialized lemmas, and the stage where a route failed.
Set `trace.vampire.replay` to inspect individual proof steps during Lean replay.
Set `vampire.outputPath` to keep the TPTP input and Vampire's output.

## Saving and replaying proofs

Use `vampire?` with the same premises and settings as `vampire`. For example,
turning off direct proofs here makes the example exercise the prover.

```lean
example (P Q : Prop) (h : P) (f : P → Q) : Q := by
  vampire? only [h, f] (directProof := false)
```

Accept the **Try this** suggestion and commit the files it names alongside
your source. A replacement might look like this, with the actual filename
determined by the proof.

```lean
  vampire_replay "vampire-proofs/2405708182477213771.tstp" only [h, f] (directProof := false)
```

- Paths are relative to the Lean source file. Each generated file contains
  Vampire's TSTP proof and a comment identifying the exported problem.
  Keep the comment when moving a proof.
- A split goal or a grounding retry can use several proofs. The suggestion
  lists their paths before `only`, the facts and the settings. A purely
  Lean proof needs no files, for example `vampire_replay only [h]`.
- To replay one existing Vampire proof, supply its TSTP file directly.
  A single file may omit the query comment. The selected premises and
  export must still match the proof's inputs. Replay rejects unused
  certificates. If Lean closes the goal before replaying the supplied
  proof, try `(directProof := false)`.
- Both tactics bypass the proof cache and try export routes sequentially.
  `vampire?` checks the suggestion with Vampire disabled before offering it.
  `vampire_replay` runs the Lean preparation, export, decoding, validation
  and proof reconstruction again. It never falls back to launching Vampire.
  The bundled TPTP parser is still required.
- If an edit changes the export or a certificate no longer checks, rerun
  `vampire?` to regenerate the affected proof. An existing compiled
  `.olean` can skip elaboration, so recheck the Lean file after editing a
  certificate alone. If a successful search cannot be reproduced offline,
  `vampire?` keeps the proof and reports a warning instead of suggesting a
  replacement.

## Leaving goals open

Use `vampire (leaveGoals := true)` for one call or `set_option vampire.leaveGoals true`
for a section. The tactic tries to finish the goal first. If search runs out
of time, finds a model, gives up, or cannot replay a proof, the tactic can
return ordinary Lean goals for subsequent tactics.

```lean
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  vampire only [hq] (leaveGoals := true)
  · exact hp
  · exact hr
```

The tactic tries every branch of a supported constructor or extensionality
split, including branches after an unsuccessful one. Remaining goals keep
their original order. Partial mode tries
decomposition after the whole goal so a partial result cannot preempt a
complete proof. Parallel searches within each attempt remain available.

A proof can also depend on a sort being inhabited. When VampireHammer
proves the goal assuming `Nonempty α` and cannot finish the empty case,
it leaves that case open with `hEmpty : ¬ Nonempty α`. The user can still
use hypotheses excluded from automatic search by `only`.

```lean
example (α : Type) (P : Prop) (h : α → P) (hα : Nonempty α) : P := by
  vampire only [h] (leaveGoals := true)
  exact False.elim (hEmpty hα)
```

`decomposeGoals` controls structural splits and `deferInhabitants` controls
inhabitation splits independently. If neither split produces a partial
proof, the original goal stays open.

Lean still requires a proof of every open goal. Partial proofs are never
cached. Invalid hints, failed prover launches and malformed certificates
still raise errors. Use the default mode inside `first` or `repeat` when you
need an unsuccessful attempt to fail, since partial mode can succeed without
changing the goal.

## Options

| Option | Default | Description |
| --- | --- | --- |
| `vampire.alignInstantiatedDefinitions` | `true` | In per-fact unfolding mode, extend the ground problem with expanded copies and defining equations |
| `vampire.alignNestedDefinitions` | `true` | Align logical definitions nested in the goal with the same definitions in selected facts |
| `vampire.attributeLemmaLimit` | `24` | Maximum automatically selected simp/grind/rewrite-index theorem instances |
| `vampire.attributeLemmaRounds` | `2` | Bounded rounds of premise discovery at newly exposed terms (at most four) |
| `vampire.attributeLemmas` | `true` | Select relevant simp and grind theorem instances for the TF0 problem |
| `vampire.autoUnfold` | `true` | Unfold definitions whose applications require higher-order TF0 arguments |
| `vampire.autoUnfoldLimit` | `32` | Maximum automatic definition expansions per source fact |
| `vampire.cache` | `true` | Reuse completed Lean proofs through the in-memory and disk caches |
| `vampire.cacheDir` | `""` | Override the directory for persistent proof entries. Relative paths resolve from Lean’s working directory. |
| `vampire.clauseFeedback` | `false` | [Use clauses from a short Vampire search](CLAUSE_FEEDBACK.md) to select additional Lean theorems. Requires `lake build vampireFeedback`. Disabled by `only`. |
| `vampire.coercionBridges` | `true` | Relate coerced bundled maps to the plain functions of the problem (from bundled-map hints and `@[simp]` coercion lemmas) |
| `vampire.coercionLaws` | `true` | Add checked injectivity and pointwise extensionality laws for observed coercions and projections in the wide export, using structure fields, constructor equality or Mathlib lemmas |
| `vampire.datatypes` | `true` | Declare recursive inductives as Vampire datatypes and enable structural induction. Run that rendering first in sequential wide search or race it with the other renderings in parallel. Requires support for TPTP `datatype` units. |
| `vampire.dataWitnessHeartbeats` | `4000` | Shared heartbeat allowance for optional data-witness instantiation (0 disables it) |
| `vampire.dataWitnesses` | `true` | Instantiate data arguments of explicit premises using hints, local bundled values and applications of their coercions or function-valued data fields |
| `vampire.leaveGoals` | `false` | [Leave unresolved goals open](#leaving-goals-open) for subsequent tactics. |
| `vampire.decomposeGoals` | `true` | Try bounded constructor or extensionality decomposition alongside the main attempt when parallel workers are available, or after it fails in sequential search. |
| `vampire.decompositionGoalLimit` | `8` | Maximum branches per decomposition, capped at 8. Zero disables decomposition. |
| `vampire.decompositionProcessors` | `50` | With `parallel`, a goal the decomposition can split races it against the main attempt from the start. The decomposition gets this percentage of the processors first (rounded up), and the main attempt the rest (at least one). Both may use the whole `timeLimit`. |
| `vampire.decompositionReserve` | `30` | In sequential search with a finite `timeLimit`, percentage of the search budget held back from the main attempt when the goal can be decomposed. The branches get the reserve and the main attempt's unspent time, divided equally among those still to prove. |
| `vampire.deferInhabitants` | `true` | Retry with `Nonempty` assumptions for up to four ground sorts whose inhabitation is unknown. Prove the empty cases for assumptions used in the proof. |
| `vampire.definitionLemmas` | `false` | Include compiler-generated defining equations in bounded premise discovery |
| `vampire.definitionalInverses` | `true` | Within wide definition alignment, export Lean-checked inverse equations for observed unary functions and injectivity facts for eligible constructor projections |
| `vampire.diagnosticCase` | `""` | Case identity attached to durable diagnostic events in batched benchmarks |
| `vampire.directProof` | `true` | Try to close the goal from the selected facts before calling Vampire. In `only` mode this includes [chained applications, selected rewrites and a shared unfolding plan](EXPORT.md#using-the-supplied-premises-directly). |
| `vampire.directProofHeartbeats` | `2000` | Heartbeat allowance shared by the attempts within each optional direct proof pass (0 disables them) |
| `vampire.diskCache` | `true` | Reuse cached Lean proofs across processes and builds |
| `vampire.executable` | `""` | Path to the Vampire executable (empty: the package-built Vampire, else `vampire` on PATH) |
| `vampire.exposeGoalBinders` | `true` | Expose definitionally hidden universal binders before negating the goal. For a quantified property of a composite map, expose the selected evidence for each stage when available |
| `vampire.extLemmas` | `true` | Select `@[ext]` theorems at the types of the problem's equations, instantiated at their sides |
| `vampire.feedbackLemmas` | `8` | Maximum additional theorems selected per feedback round. Zero disables the probe and the upper bound is 32. |
| `vampire.feedbackSeconds` | `2` | Seconds allocated to the feedback probe, capped at half of the remaining finite search budget. Zero disables the probe. |
| `vampire.grindMaxHeartbeats` | `100000` | Heartbeat limit (in thousands) for each `grind` fallback step; 0 uses only the enclosing limit |
| `vampire.instanceDefinitions` | `true` | Add the defining equivalence of proposition-valued class operations whose instance is declared in the current module and reduces to a logical formula |
| `vampire.irAlignDefinitions` | `true` | Expose selected implications and align shared function arguments in `grind` and `plan` modes. Enable ground equations, unfoldings, coercions and inverses. |
| `vampire.irAlternativeAttempt` | `true` | For class-polymorphic premises, try "monomorphize" after "equations" and "equations" after either other mode. Parallel searches can race the alternatives. |
| `vampire.irAlternativeShare` | `30` | Percentage reserved for the alternative instance mode in sequential search. The implicit share is 55 for monomorphic retries in `only` mode with at least four seconds remaining. An explicit value always takes precedence. |
| `vampire.irConstructorWitness` | `true` | Try a bounded search after a selected existential equality exposes a constructor for a local value. In `only` mode also expose related facts about witnesses of selected existential hypotheses. |
| `vampire.irEquationClosure` | `true` | Follow definitions into their equations. The default unfolding plan can infer equations for a recursive head of a goal equality in the current module. On the wide route this includes polymorphic premises. In grind mode the ground closure also runs when this option is disabled. |
| `vampire.irDefinitionEquations` | `true` | Add checked equations for small definitions in ground facts and allow saturation-guided reductions during refinement. |
| `vampire.irEncoding` | `true` | Also search higher-order inputs using their first-order encoding in TF0 or TF1. |
| `vampire.irEncodingFirst` | `false` | vampire: try the first-order encoding of a higher-order problem before the native rendering |
| `vampire.irGroundingMode` | `"worklist"` | Ground dependent premises with a relevance worklist, the original two passes (`"current"`), or those passes repeated (`"extra"`) |
| `vampire.irGroundingRetryLimit` | `128` | Maximum worklist premise revisits after the first pass |
| `vampire.irEraseUniverses` | `true` | Keep facts with fixed or shared levels polymorphic during mixed-universe search. Lean checks the levels during grounding and replay. `irGroundUniverses` takes precedence. |
| `vampire.irGroundUniverses` | `false` | vampire: make a problem whose sorts span several universes ground before the search, instead of searching it in universe-free TF1 and making the proof ground afterwards |
| `vampire.irProofDirectedGrounding` | `true` | Briefly reprove a polymorphic refutation with grounded facts when its universes differ or replay lacks sort inhabitants |
| `vampire.irProofSelectorProjection` | `true` | On the focused route, export a selected rule about a proof-dependent value as a guarded existence statement when the goal does not mention the selector. |
| `vampire.irEraseInstanceSorts` | `false` | With irInstanceMode "equations" or "specialize", sorts do not depend on instances (`@MulAction G α inst` is the sort `MulAction(G, α)`), so facts over dependent instance binders stay polymorphic; replay recovers each instance from the symbols' recorded instance terms or by unification within its step |
| `vampire.irGuardedCarriers` | `true` | Export the checked predicates of observed subtype values. On the wide route, also rewrite supported indexed quantifiers to guarded natural numbers or padded packed carriers |
| `vampire.irGuardedSections` | `true` | Represent supported dependent functions and predicates on them using guarded sections of packed fibers |
| `vampire.irDependentTypingGuards` | `true` | Relate paired binders `x : B i` and `y : C (k x)` with a checked joint typing guard. The wide route and targeted refinement can use it when the goal mentions a matching predicate. |
| `vampire.irIndexedInversion` | `true` | Export checked constructor exhaustiveness at observed indexed types and pass constructor witnesses to replay |
| `vampire.irInstanceMode` | `"equations"` | "equations" keeps polymorphic facts and adds instance equalities. "specialize" uses directly matched instances in focused search and also keeps general facts in wide search, with up to two copies per selected premise and twelve total. "monomorphize" replaces matched premises and specializes operation symbols. |
| `vampire.irIterativeDiscovery` | `true` | Follow concrete operations from the goal and selected local hypotheses through linked facts, checked instances and unfolded copies. Requires instance handling, definition alignment and wide search in "equations" or "specialize" mode. |
| `vampire.irInstances` | `true` | vampire: monomorphize facts with instance arguments where they meet the problem, canonicalize instances, and specialize constants to their ground instance arguments |
| `vampire.irNaming` | `8` | Vampire's formula-naming threshold for `vampire` (0 disables naming) |
| `vampire.irOptions` | `""` | Additional Vampire options for `vampire`, separated by spaces |
| `vampire.irSetsAsPredicates` | `false` | Use predicates `α → Prop` for sets and function application for membership. The default uses opaque sets first. The sequential monomorphization retry in `only` mode may also try predicates. Set this option explicitly, even to `false`, to keep one representation across attempts. |
| `vampire.lawInstances` | `true` | Discover Std law instances for source operations and add their laws as facts |
| `vampire.normalizeCoercions` | `true` | Add copies of instantiated facts whose coercions are in simp normal form |
| `vampire.normalizeProofArguments` | `true` | Reduce definitionally redundant proof arguments and reflexive equality transports |
| `vampire.objectLaws` | `false` | Specialize quantified indices of local structure laws using matching local family types. Up to three copies per law and twelve per collection (experimental). |
| `vampire.outputPath` | `""` | Save the TPTP input and append `.out` for solver output. Search routes insert a tag before the extension, e.g. `query.tf0-12345.p` for `query.p`. |
| `vampire.projectLocalStructures` | `false` | Allow wide export with `vampire only [*]` to project proof fields of local records. |
| `vampire.projectLocalInstances` | `false` | In the wide export for `vampire only [*]`, project up to 32 [checked proof fields](EXPORT.md#1-collecting-the-facts) of local instance binders. Requires the wildcard and leaves library premise selection disabled |
| `vampire.parallel` | `true` | Race native HO and checked FO search after shared monomorphization, and concurrently try goal decomposition when enabled; overrides routedSlices |
| `vampire.portfolioCores` | `0` | Maximum workers per portfolio. Zero fills the allocation, accounting for Linux CPU affinity when the Hammer loads. Parallel search gives each HO attempt one processor and divides the rest between direct and split searches. |
| `vampire.rewriteIndexLemmas` | `true` | Also select equations and equivalences from the whole environment whose side matches a problem term (the index of `rw?`), not only attributed ones |
| `vampire.rewriteIndexLemmasPerTerm` | `6` | Maximum rewrite-index candidates tried per problem term, the ones sharing most symbols with the problem first |
| `vampire.routedSlices` | `true` | In sequential search with a finite `timeLimit`, time-slice a problem with both higher- and first-order renderings: native HO gets `sliceHoFirst` percent first, FO gets `sliceFo` percent plus what HO left unspent, and HO searches again with extensionality by abstraction and the rest only if FO ended early (a finite model, `GaveUp` or another failure, not a timeout) |
| `vampire.projectionDefinitions` | `true` | Add defining equations for structure projections. On the wide route, expose computing subtype data equalities and connect observed subtype operations to their use in selected premises. |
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
| `vampire.terminationAwareFeedback` | `false` | With `clauseFeedback`, favor unresolved clauses after a model and combine productive and unresolved rankings after a timeout or give-up. See [the feedback protocol](CLAUSE_FEEDBACK.md). |
| `vampire.timeLimit` | `10` | External proof-search allowance in seconds, per attempt in parallel mode and shared by all searches of a call in sequential mode, measured as Vampire run time (0 means unlimited; `routedSlices` and `decompositionReserve` require a positive budget) |
| `vampire.focusedSearch` | `true` | When more than one second remains, spend up to one second trying local and specialized premises first. If a mixed-universe refutation leads to a timeout on its full grounded query, the tactic can retry that query once before wide search, using the smaller of 500 ms and one quarter of the remaining budget. |
| `vampire.irStagedExport` | `true` | Try a smaller checked problem when focused preprocessing reaches its heartbeat allowance. A model can trigger an additional search with checked facts derived from unresolved selected premises. |
| `vampire.irSaturationRefinement` | `true` | On a focused model, use short goal clauses in the saturation set to select checked predicate and equality reductions, following short ground naming equations. Requires staged export, definition alignment and definition equations. |
| `vampire.irFocusedSpecialization` | `true` | Retry at observed instances after a TH1 timeout or a TF1 model. Only TH1 reserves time in advance. A TF1 retry requires a smaller input and uses the remaining focused time. After the staged fallback, a model on the full focused query triggers compact specialization. Requires staged export, instance equations, alternative attempts and first-order encoding. |
| `vampire.irPlanRetry` | `true` | After a focused timeout, try a smaller specialized first-order input with problem-wide unfolding. Requires focused specialization, at least two seconds left and no explicit `unfoldMode`, `unfold` or `defeq` setting. Uses up to 500 ms before wide search. |
| `vampire.irStagedExportHeartbeats` | `3000` | Lean heartbeat allowance for the initial focused export, in the same units as `maxHeartbeats`. Set to `0` to disable staged export. The focused attempts share one solver budget. |
| `vampire.unfoldMode` | `"plan"` | In `grind` mode unfold `[reducible]` definitions in source facts and add checked implications, equations and small expanded copies. In `plan` mode unfold selected definitions throughout the problem, including with `vampire only`. |
| `vampire.unfoldingPlan` | `true` | In `plan` mode decide which definitions to unfold once per problem. Disabling the option makes that decision per fact. In `grind` mode allow the wide alignment pass to add small expansion plans. |
| `vampire.use_portfolio` | `true` | Use Vampire portfolio mode, for first- and higher-order problems |

## Proof cache

When Lean re-elaborates a declaration, `vampire` can reuse a saved proof
for the same goal, local context, tactic request, and relevant options.
A disk entry can include the proof bodies of helper theorems generated
during replay. Lean checks the resulting proof against the goal in the
current environment before using it. If the entry is missing, unreadable,
stale, or fails that check, the tactic proceeds with proof search. When
Lake reuses an up-to-date `.olean` file, it imports the compiled declaration
without running the tactic or looking up its cached proof.

The default directory is `.lake/vampire-proof-cache` under the nearest Lake
project containing the source file. If the source is outside a Lake project,
Lean looks for a Lake project from its working directory and otherwise uses
`.lake/vampire-proof-cache` there. Treat these files as local build output.
You can delete the cache directory to reclaim space or force a cold run in
a new Lean process.

Use `set_option vampire.diskCache false` to keep reuse within a single Lean
process. Use `set_option vampire.cache false` to disable both caches when
you need fresh TPTP input and solver output. The
[fixed-premise evaluator](../Tests/testdata/fixed-premises/README.md) disables
caching so its results measure the configured prover search.

## Single-core runs

Disable concurrent search routes and cap the workers within each portfolio.

```lean
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
```

The cache setting forces fresh queries for benchmarking. On Linux the
automatic allocation also respects `Cpus_allowed_list` in `/proc/self/status`
when Lean loads the Hammer. Pin the process before startup if using `taskset`.
On systems without that field the default is the hardware thread count.

## Diagnosing definition alignment

`vampire.definitionalInverses` is enabled by default. On the wide route,
when `vampire.irAlignDefinitions` is enabled, it adds equations of the
form `∀ x, g (f x) = x` for unary functions found in the instantiated
problem when Lean checks the composition by definitional equality. It also
adds checked injectivity facts when a function is definitionally equal to
the sole field projection of a non-class structure. Compositions that
already occur in the facts and have matching input and output types
get priority among the 32 candidate functions. Discovery, inverse checks
and projection checks share up to 2,000 heartbeats per invocation.
`vampire.irAlignDefinitions` controls the entire alignment pass over ground
facts, including the equation and coercion stages that have their own settings.
It also controls the earlier step that exposes implications inside quantified
premises and matches [shared function arguments](EXPORT.md#shared-function-arguments)
in `grind` and `plan` modes. The reduced fallback keeps these statements
and limits equations to definitions requested by the goal.
Use `set_option trace.vampire.unfold true` to see which comparisons stay
folded and which predicates connect selected statements.
Use `set_option trace.vampire.routes true` to inspect the resulting assertions.
See [definition alignment](EXPORT.md#5-facts-over-the-ground-problem).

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
| `vampire.raceWorker` | `false` | Internal flag set by the tactic inside a parallel worker. |
| `vampire.onlyFacts` | `false` | Internal: restrict vampire only to selected source facts |
| `vampire.opaqueSets` | `false` | Internal (set by vampire): a `Set α` argument is first-order data, not a predicate, so its applications are not unfolded |
