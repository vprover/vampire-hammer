import Lean

/-!
Options shared by the export and capture tactics. Registration names and defaults are the public
configuration interface.
-/

open Lean

register_option vampire.onlyFacts : Bool := {
  defValue := false
  descr := "Internal: restrict vampire only to selected source facts"
}

register_option vampire.cache : Bool := {
  defValue := true
  descr := "Reuse completed kernel-checked Lean proofs from the proof caches"
}

register_option vampire.diskCache : Bool := {
  defValue := true
  descr := "Reuse checked proofs across Lean processes; false keeps only the in-memory cache"
}

register_option vampire.cacheDir : String := {
  defValue := ""
  descr := "Directory for persistent proof entries; empty uses the project-local .lake/vampire-proof-cache"
}

/-- Base path for the generated TF0 input and raw process artifacts. Vampire
always communicates through stdin/stdout; these files are only diagnostics.
Empty (the default) writes nothing, except that `vampire_export` falls back to
`artifacts/example.p`. -/
register_option vampire.outputPath : String := {
  defValue := ""
  descr := "If set, save the TPTP input here and raw Vampire output beside it"
}

/-- Program invoked by `vampire`; normally the Vampire binary. Empty
selects the binary built by this package (`lake build vampire`), falling back
to `vampire` on `PATH`. -/
register_option vampire.executable : String := {
  defValue := ""
  descr := "Path to the Vampire executable (empty: the package-built Vampire, else `vampire` on PATH)"
}

/-- Vampire's formula-naming threshold on the IR route (`vampire`); `0`
disables naming. Vampire's own default is `8`. -/
register_option vampire.irNaming : Nat := {
  defValue := 8
  descr := "Vampire's formula-naming threshold for `vampire` (0 disables naming)"
}

/-- Additional Vampire options for `vampire`, separated by spaces, for
example `--equality_proxy RSTC`. -/
register_option vampire.irInstances : Bool := {
  defValue := true
  descr := "vampire: monomorphize facts with instance arguments where they meet the problem, canonicalize instances, and specialize constants to their ground instance arguments"
}

register_option vampire.irEncoding : Bool := {
  defValue := true
  descr := "vampire: also search a ground higher-order problem in its first-order (TF0) encoding"
}

register_option vampire.irEncodingFirst : Bool := {
  defValue := false
  descr := "vampire: try the first-order encoding of a higher-order problem before the native rendering"
}

register_option vampire.irInstanceMode : String := {
  defValue := "equations"
  descr := "vampire with irInstances: \"monomorphize\" instantiates facts with instance arguments where they meet the problem and specializes constants to their ground instances; \"equations\" keeps facts polymorphic and exports the definitional equalities between instance terms (proved by rfl)"
}

register_option vampire.irGroundingMode : String := {
  defValue := "worklist"
  descr := "Dependent premise grounding: worklist revisits premises when relevant applications appear, current runs the original two passes, and extra runs those two passes twice"
}

register_option vampire.irGroundingRetryLimit : Nat := {
  defValue := 128
  descr := "Maximum premise revisits after the first worklist pass for dependent premise grounding"
}

register_option vampire.irGuardedCarriers : Bool := {
  defValue := true
  descr := "Relativize supported indexed quantifiers to guarded first-order carriers"
}

register_option vampire.irGuardedSections : Bool := {
  defValue := true
  descr := "Encode quantification over dependent functions using guarded sections of packed fibers"
}

register_option vampire.irIndexedInversion : Bool := {
  defValue := true
  descr := "Export Lean-certified constructor exhaustiveness at observed indexed types and pass constructor witnesses to replay"
}

register_option vampire.irEraseInstanceSorts : Bool := {
  defValue := false
  descr := "vampire with irInstanceMode \"equations\": sorts do not depend on instances (`@MulAction G α inst` is the sort `MulAction(G, α)`), so a fact over dependent instance binders (`[Group G] [MulAction G α]`) stays polymorphic; replay recovers each instance from the instance terms recorded with the symbols (`IR.Annotations`) or by unification within its step"
}

register_option vampire.irAlternativeAttempt : Bool := {
  defValue := true
  descr := "vampire with irInstances, when a selected fact is polymorphic over a class instance: also search the goal's export in the other irInstanceMode (\"monomorphize\" behind the default \"equations\", and the reverse), racing the other renderings in parallel mode and after they fail otherwise"
}
register_option vampire.irAlternativeShare : Nat := {
  defValue := 30
  descr := "Percentage of the remaining sequential search budget reserved for the alternative instance mode. Defaults to 55 for monomorphic retries in only mode with at least four seconds remaining, otherwise 30. An explicit setting takes precedence"
}

register_option vampire.irSetsAsPredicates : Bool := {
  defValue := false
  descr := "vampire: export sets as predicates `α → Prop` (membership as application, higher-order) instead of an opaque sort `Set α` with a membership predicate. By default the sequential alternative in `only` mode may also try predicates. Set this option explicitly to fix the representation across routes"
}

register_option vampire.datatypes : Bool := {
  defValue := true
  descr := "vampire: enable a first-order rendering with recursive datatypes and structural induction. Try it first in sequential search or race it in parallel. Requires Vampire support for TPTP `datatype` units."
}

register_option vampire.irAlignDefinitions : Bool := {
  defValue := true
  descr := "Use selected implication rules during goal preparation and export, and add equations and coercion facts over ground facts"
}

register_option vampire.irDefinitionEquations : Bool := {
  defValue := true
  descr := "vampire: add the defining equations of small non-recursive definitions in the ground facts that nothing else defines (`id x = x`)"
}

register_option vampire.irEquationClosure : Bool := {
  defValue := true
  descr := "vampire: add Lean's equation lemmas of the definitions the ground facts apply (also behind a \
    concrete instance: `-x` at `ℤ` is `Int.neg x`), closed under the definitions they introduce, and the \
    constructor forms of closed values (`-1 = Int.negSucc 0`, `2 = Nat.succ 1`)"
}

register_option vampire.irGroundUniverses : Bool := {
  defValue := false
  descr := "vampire: make a problem whose sorts span several universes ground before the search, instead of searching it in universe-free TF1 and making the proof ground afterwards"
}

register_option vampire.irProofDirectedGrounding : Bool := {
  defValue := true
  descr := "After a mixed-universe polymorphic refutation, briefly try grounding and reproving from its cited facts before using the full problem"
}

register_option vampire.irOptions : String := {
  defValue := ""
  descr := "Additional Vampire options for `vampire`, separated by spaces"
}

/-- Use a portfolio when no encoded strategy is supplied. -/
register_option vampire.use_portfolio : Bool := {
  defValue := true
  descr := "Use Vampire portfolio mode (first- and higher-order problems)"
}

register_option vampire.portfolioCores : Nat := {
  defValue := 0
  descr := "Maximum workers per FO portfolio (0 fills its processor allocation, subject to Linux CPU affinity at startup). Parallel search reserves one processor for HO and divides processors between direct and split searches"
}

register_option vampire.parallel : Bool := {
  defValue := true
  descr := "Race native HO and checked FO search after shared monomorphization, and concurrently try goal decomposition when enabled; overrides routedSlices"
}

/-- The time-sliced schedule of sequential search (`IR.SearchClock`). -/
register_option vampire.routedSlices : Bool := {
  defValue := true
  descr := "In sequential search, time-slice the renderings of a problem that has both: native HO gets its share first, FO then gets its share plus any time HO left unspent, and HO searches again with the alternate strategy only if FO ended early (a finite model, GaveUp or another failure, not a timeout); requires a finite timeLimit"
}

register_option vampire.sliceHoFirst : Nat := {
  defValue := 20
  descr := "Percentage of the search budget for the first native HO slice of routedSlices"
}

register_option vampire.sliceFo : Nat := {
  defValue := 80
  descr := "Percentage of the search budget for the FO slice of routedSlices (plus unspent time of the first HO slice)"
}

register_option vampire.decompositionProcessors : Nat := {
  defValue := 50
  descr := "With parallel, percentage of the processors (rounded up, leaving at least one) given first to the goal decomposition that races the main attempt when the goal is one it can split"
}

register_option vampire.decompositionReserve : Nat := {
  defValue := 30
  descr := "In sequential search with a finite timeLimit, percentage of the search budget held back from the main attempt for goal decomposition when the goal is one it can split; unspent main time is returned to it"
}

/-- Collect algebraic laws from `Std` law instances for the binary operations
occurring in the requested source facts. -/
register_option vampire.lawInstances : Bool := {
  defValue := true
  descr := "Discover Std law instances for source operations and add their laws as facts"
}

/-- Maximum number of seconds Vampire may spend searching for a proof. -/
register_option vampire.timeLimit : Nat := {
  defValue := 10
  descr := "External proof-search allowance in seconds, per attempt in parallel mode and shared by all searches of a call in sequential mode (0 means unlimited; routedSlices and decompositionReserve require a positive budget)"
}

register_option vampire.clauseFeedback : Bool := {
  defValue := false
  descr := "Probe Vampire for goal-derived clauses and use their symbols to select additional theorems (disabled by only)"
}

register_option vampire.terminationAwareFeedback : Bool := {
  defValue := false
  descr := "With clauseFeedback, rank productive and unresolved clauses separately and blend them by probe status"
}

register_option vampire.feedbackSeconds : Nat := {
  defValue := 2
  descr := "Seconds for the clause feedback probe, capped at half the remaining search budget (0 disables)"
}

register_option vampire.feedbackLemmas : Nat := {
  defValue := 8
  descr := "Maximum additional theorems selected from clause feedback (0 disables, maximum 32)"
}

register_option vampire.focusedSearch : Bool := {
  defValue := true
  descr := "Try local and specialized premises with a one-second search before widening the premise set"
}

register_option vampire.irStagedExport : Bool := {
  defValue := true
  descr := "Try a reduced export and targeted checked enrichment before retrying costly focused preprocessing"
}

register_option vampire.irFocusedSpecialization : Bool := {
  defValue := true
  descr := "After a focused TH1 timeout or TF1 model, try a first-order export specialized at the problem's instances within the focused search budget"
}

register_option vampire.irStagedExportHeartbeats : Nat := {
  defValue := 3000
  descr := "Lean heartbeat checkpoint for focused export before staging (0 disables the checkpoint)"
}

register_option vampire.deferInhabitants : Bool := {
  defValue := true
  descr := "Assume `Nonempty α` for a type variable without inhabitant and discharge the assumption only if the proof uses it"
}

namespace VampireHammer

initialize registerTraceClass `vampire
initialize registerTraceClass `vampire.routes
/-- Wall time of the premise enrichment phases and of each prover run. -/
initialize registerTraceClass `vampire.timing

/-- TEMPORARY (benchmark): append `line` to the file `VAMPIRE_TIMING_LOG` names, if set. -/
def timingLog (line : String) : IO Unit := do
  if let some path ← IO.getEnv "VAMPIRE_TIMING_LOG" then
    let handle ← IO.FS.Handle.mk path .append
    handle.putStrLn line

end VampireHammer

-- Experimental schedules are available to implementation tests only. These
-- keys are deliberately unregistered, so neither set_option nor vampire's
-- inline settings expose them as user options.
namespace VampireHammer.InternalSearch

def staged (options : Lean.Options) : Bool :=
  options.getBool `vampire.internal.stagedSearch false

def routed (options : Lean.Options) : Bool :=
  options.getBool `vampire.internal.routedSearch false

def routeOverride (options : Lean.Options) : String :=
  options.get `vampire.internal.routeOverride ""

def prepareAsync (options : Lean.Options) : Bool :=
  options.getBool `vampire.internal.prepareHigherOrderAsync true

end VampireHammer.InternalSearch
