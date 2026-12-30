import Lean.Meta.Tactic.TryThis
import VampireHammer.Lemma
import VampireHammer.IR.Check
import VampireHammer.IR.ConsequenceProjection
import VampireHammer.IR.Reify
import VampireHammer.IR.Instances
import VampireHammer.IR.TargetedEnrichment
import VampireHammer.IR.Structures
import VampireHammer.IR.Datatypes
import VampireHammer.IR.IndexedInversion
import VampireHammer.IR.Fibers
import VampireHammer.IR.GuardedCarriers
import VampireHammer.IR.DependentTypingGuards
import VampireHammer.IR.SubtypeProjection
import VampireHammer.IR.ProofSelectorProjection
import VampireHammer.IR.Encoding
import VampireHammer.IR.Cache
import VampireHammer.IR.SearchClock
import VampireHammer.IR.ClauseFeedback
import VampireHammer.IR.Monomorphize
import VampireHammer.IR.Interpret
import VampireHammer.IR.TPTP
import VampireHammer.IR.Proof.Validate
import VampireHammer.IR.Replay
import VampireHammer.IR.IteAxioms
import VampireHammer.Premise
import VampireHammer.Export.Premises
import VampireHammer.Export.BridgeLemmas
import VampireHammer.Export.QuantifiedIff
import VampireHammer.Export.Processors
import VampireHammer.Export.Parallel
import VampireHammer.Export.SearchBudget
import VampireHammer.Export.DirectProof
import VampireHammer.Export.CompositionLaws
import VampireHammer.IR.Alignment
import VampireHammer.IR.Discovery
import VampireHammer.ProcessRunner
import VampireHammer.IR.FailureReport
import VampireHammer.GoalPreparation
import VampireHammer.GoalDecomposition
import VampireHammer.IR.ConstructorWitness
import VampireHammer.EmptyDomains
import VampireHammer.Options
import VampireHammer.TSTP

/-!
# Hammer interface of the IR

Translation of Lean facts into an IR problem, the `vampire [h₁, h₂, *]`
tactic, which proves the goal through the IR route end to end, and
observational tactics for its stages:

* `vampire_export [h₁, h₂, *]` logs the TPTP problem for the goal;
* `vampire_status [h₁, h₂, *]` also runs Vampire and logs its SZS status;
* `vampire_decode [h₁, h₂, *]` also decodes Vampire's proof into the IR and
  validates it against the problem.

The observational tactics do not change the goal.

Every translated fact is checked by interpreting it back into Lean and
comparing it with its source statement by definitional equality. So a proof of
the source statement also proves the interpreted IR statement, which is the
property replay will rely on.
-/

register_option vampire.leaveGoals : Bool := {
  defValue := false
  descr := "Keep solved branches and leave unresolved Lean goals for subsequent tactics"
}

register_option vampire.irEraseUniverses : Bool := {
  defValue := true
  descr := "Keep shared and fixed universe parameters polymorphic during mixed-universe search. Lean checks the levels when grounding the proof. irGroundUniverses takes precedence."
}

register_option vampire.irPlanRetry : Bool := {
  defValue := true
  descr := "After a focused timeout, try a smaller first-order export with problem-wide unfolding before wide search"
}

namespace VampireHammer.IR

open Lean Meta Elab Tactic

private abbrev RouteLog := IO.Ref (Array MessageData)

private def routeMessage (log? : Option RouteLog) (message : MessageData) : MetaM Unit := do
  if let some log := log? then
    let message ← addMessageContext message
    log.modify (·.push message)
  else trace[vampire.routes] message

private def routeStage (log? : Option RouteLog) (route stage : String) (action : MetaM α) :
    MetaM α := do
  let start ← IO.monoMsNow
  try
    tryCatchRuntimeEx action fun error => do
      unless error.isInterrupt do
        routeMessage log? m!"{route} failed during {stage}: {error.toMessageData}"
      throw error
  finally
    VampireHammer.timingLog s!"PHASE\t{stage}\t{route}\t{(← IO.monoMsNow) - start}"

private def exportStage (route : String) (action : TacticM α) : TacticM α :=
  FailureReport.timed route .export do
    let start ← IO.monoMsNow
    try
      tryCatchRuntimeEx action fun error => do
        unless error.isInterrupt do
          trace[vampire.routes] "{route} failed during export: {error.toMessageData}"
        throw error
    finally
      VampireHammer.timingLog s!"PHASE\texport\t{route}\t{(← IO.monoMsNow) - start}"

structure Translation where
  problem : Problem
  /-- Sources that could not be translated faithfully, with the reason. -/
  rejected : Array (Name × MessageData) := #[]
  /-- Reifier identities for extending the problem without translating it again. -/
  reifyState : ReifyState := {}

private def logTranslation (route stage : String) (inputSources : Nat)
    (translation : Translation) : MetaM Unit := do
  unless (← IO.getEnv "VAMPIRE_TIMING_LOG").isSome do return
  let rejected ← translation.rejected.mapM fun (name, reason) => do
    pure <| Json.mkObj [("source", toJson name.toString), ("reason", toJson (← reason.toString))]
  let entry := Json.mkObj [
    ("route", toJson route), ("stage", toJson stage), ("input_sources", toJson inputSources),
    ("translated_facts", toJson translation.problem.facts.size), ("rejected", toJson rejected)]
  VampireHammer.timingLog s!"TRANSLATION\t{entry.compress}"

/-- Whether the interpretation of a fact is definitionally equal to its source. -/
private def roundTrips (sig : Signature) (fact : Fact) : MetaM Bool := do
  -- Interpreted at the new depth: the metavariables of erased instances
  -- (`Interp.erased`) are then assignable by the comparison.
  if ← withNewMCtxDepth do isDefEq (← sig.interpFact fact) fact.statement then return true
  -- Up to the `Decidable` instances of conditionals, which replay bridges
  -- (`ite_eq_ite'`): interpretation synthesizes them again, possibly at an
  -- unfolded type (`Option α` for `WithTop α`).
  let classical (e : Expr) : Expr := e.replace fun e =>
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      some (mkAppN e.getAppFn #[args[0]!, args[1]!,
        mkApp (mkConst ``Classical.propDecidable) args[1]!, args[3]!, args[4]!])
    else none
  withNewMCtxDepth do
    let interpreted ← sig.interpFact fact
    if (interpreted.find? (·.isConstOf ``ite)).isNone then return false
    isDefEq (classical interpreted) (classical fact.statement)

/-- The universe parameters in the sorts of a statement's prenex type
parameters. -/
private partial def prenexLevels (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e.consumeMData with
  | .forallE _ d b _ =>
    if Reify.isTypeParamDomain d then
      prenexLevels b ((collectLevelParams {} d).params.foldl (fun a p => if a.contains p then a else a.push p) acc)
    else acc
  | _ => acc

/-- Instantiate a source's universe parameters that neither belong to the
declaration (`fixedLevels`) nor occur in the sort of a prenex type parameter.
Such a level (`u` of a type binder `α : Sort u` behind term binders, as in
`ite_eq_right`) is determined by no type argument, so it would stay a free
universe parameter of the proof. The source holds at every level; `Type`
is used. -/
def instantiateUndeterminedLevels (source : Source) (fixedLevels : List Name)
    (groundLevels : Std.HashMap Name (List Level) := {}) : MetaM Source := do
  let determined := prenexLevels source.statement
  let all := (collectLevelParams (collectLevelParams {} source.statement)
    (source.proof?.getD (.sort .zero))).params
  let undetermined := all.toList.filter fun p => !fixedLevels.contains p && !determined.contains p
  if undetermined.isEmpty then return source
  -- Prefer the levels at which the ground facts use the same constants: a
  -- lemma about `Ordinal.log.{v}` meets a goal about `Ordinal.log.{u}`, and
  -- at `Type` its sort `Ordinal.{1}` would be another sort than the goal's.
  let mut assigned : Std.HashMap Name Level := {}
  let mut levelPairs := #[]
  for c in source.statement.getUsedConstants do
    let some ground := groundLevels[c]? | continue
    let .const _ levels := (source.statement.find? fun
        | .const n _ => n == c
        | _ => false).getD (.sort .zero) | continue
    unless levels.length == ground.length do continue
    levelPairs := levelPairs.push (c, levels, ground)
    for (l, g) in levels.zip ground do
      if let .param p := l then
        if undetermined.contains p && !assigned.contains p then assigned := assigned.insert p g
  -- A level can occur only under `max`: e.g. `lift_id'` uses
  -- `Ordinal.lift.{v, max v w}` and the goal uses `Ordinal.lift.{u,u}`.
  -- Keep the bare assignments. Try a neutral level and the observed levels
  -- for unresolved parameters, accepting only a match of the entire tuple.
  let mut attempts := 0
  for (c, pattern, target) in levelPairs do
    if attempts >= 16 then break
    let remaining := (collectLevelParams {} (.const c pattern)).params.toList.filter fun p =>
      undetermined.contains p && !assigned.contains p
    if remaining.isEmpty then continue
    let matchesWith (seed : Level) :=
      let values := undetermined.map fun p =>
        assigned.getD p (if remaining.contains p then seed else Level.one)
      (pattern.zip target).all fun (l, g) =>
        (l.instantiateParams undetermined values).isEquiv g
    if matchesWith Level.one then continue
    for seed in Level.zero :: target do
      if attempts >= 16 then break
      attempts := attempts + 1
      if matchesWith seed then
        for p in remaining do assigned := assigned.insert p seed
        break
  let levels := undetermined.map fun p => assigned.getD p Level.one
  return { source with
    statement := source.statement.instantiateLevelParams undetermined levels
    proof? := source.proof?.map (·.instantiateLevelParams undetermined levels) }

/-- A repaired goal must retain a logical connective, an exposed predicate, or
term arguments of a lifted predicate. Reject an opaque propositional atom
with no term arguments. -/
private partial def usableRepairedGoal (sig : Signature) (body : Tm) : Bool :=
  match body with
  | .app (.builtin .not _) body
  | .app (.builtin .all _) (.lam _ body)
  | .app (.builtin .ex _) (.lam _ body) => usableRepairedGoal sig body
  | _ => match body.getAppFnArgs with
    | (.builtin .., _) | (.bvar .., _) => true
    | (.const id _, args) => !args.isEmpty || sig.consts[id]?.any (!·.opaqueApplication)
    | _ => false

private def freezeSignature (state : ReifyState) : ReifyState :=
  { state with frozenTycons := state.sig.tycons.size, frozenConsts := state.sig.consts.size }

/-- Translate facts into one IR problem with a shared signature. A fact that
cannot be reified, or whose interpretation does not round-trip, is reported in
`rejected` and leaves the signature unchanged. If the built-in `ite` breaks the
round trip, the fact is retried with conditionals as atoms. -/
private def translateFrom (sources : Array Source) (config : ReifyConfig) (fixedLevels : List Name)
    (state : ReifyState) (base : Array Fact) (preserveAccepted := false) : MetaM Translation := do
  let mut state := if preserveAccepted then freezeSignature state else state
  let mut facts := base
  let mut rejected := #[]
  -- Levels of the constants that the facts over the declaration's own
  -- universes use (the goal and its hypotheses).
  let mut groundLevels : Std.HashMap Name (List Level) := {}
  for statement in sources.map (·.statement) ++ base.map (·.statement) do
    unless (collectLevelParams {} statement).params.all fixedLevels.contains do continue
    for c in statement.getUsedConstants do
      if let some (.const _ levels@(_ :: _)) := statement.find? fun
          | .const n _ => n == c
          | _ => false then
        groundLevels := groundLevels.insert c levels
  for source in sources do
    let source ← instantiateUndeterminedLevels source fixedLevels groundLevels
    let mut configs := #[config]
    if config.iteBuiltin then configs := configs.push { config with iteBuiltin := false }
    let mut accepted := false
    let mut reasons : Array MessageData := #[]
    for cfg in configs do
      try
        let reify (from_ : ReifyState) (cfg := cfg) :=
          ((reifyFact source.name source.role source.statement source.proof?).run
            { config := cfg }).run from_
        let check (next : ReifyState) (fact : Fact) :=
          match (({ sig := next.sig, facts := #[fact] } : Problem).check) with
          | .ok _ => none
          | .error e => some e
        let (fact, next) ← reify state
        -- The fact must also fit the signature the earlier facts built: a
        -- symbol reified differently elsewhere would make the problem ill-typed.
        let consistent := check next fact
        -- A sort family can arise after a ground sort it covers, within the
        -- fact: `OfNat ℕ 0` of an equation, then `Zero.toOfNat0`'s
        -- `fun α => OfNat α 0` at `ℕ`. Reified again, from the state with
        -- the family, the ground sort is the family's instance.
        let (fact, next, consistent) ← if consistent.isNone then pure (fact, next, consistent)
          else
            let (fact', next') ← reify next
            match check next' fact' with
            | none => pure (fact', next', none)
            | some _ => pure (fact, next, consistent)
        -- Recover logical structure around an inconsistent application using
        -- the ordinary interpreted-atom fallback at that application.
        let (fact, next, consistent) ← if consistent.isNone then pure (fact, next, consistent)
          else try
            let (fact', next') ← reify state { cfg with checkApplications := true }
            if (check next' fact').isNone &&
                (fact'.role != .negatedConjecture || usableRepairedGoal next'.sig fact'.body) then
              pure (fact', next', none)
            else pure (fact, next, consistent)
          catch error =>
            if error.isInterrupt || error.isRuntime then throw error
            pure (fact, next, consistent)
        if let some e := consistent then
          reasons := reasons.push m!"inconsistent with the other facts: {e}"
        else if ← roundTrips next.sig fact then
          state := if preserveAccepted then freezeSignature next else next
          facts := facts.push fact
          accepted := true
          break
        else
          reasons := reasons.push m!"the IR statement is not definitionally equal to the source"
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        reasons := reasons.push ex.toMessageData
    unless accepted do
      trace[vampire] "IR rejected {source.name}: {source.statement}\nbecause {MessageData.joinSep reasons.toList "; "}"
      rejected := rejected.push (source.name, MessageData.joinSep reasons.toList "; ")
  let problem := { sig := state.sig, facts }
  if let .error e := problem.check then
    throwError "IR translation produced an ill-typed problem: {e}"
  return { problem, rejected, reifyState := state }

def translateInOrder (sources : Array Source) (config : ReifyConfig := {}) (fixedLevels : List Name := [])
    : MetaM Translation :=
  translateFrom sources config fixedLevels {} #[]

/-- Translate additional sources into the existing checked signature. Every
existing fact and declaration retains its identity and interpretation. The
problem may have been grounded, which changes facts without renumbering the
signature. Rejected extra sources leave the existing problem untouched. -/
def Translation.enrich (base : Translation) (sources : Array Source)
    (config : ReifyConfig := {}) (fixedLevels : List Name := []) : MetaM Translation := do
  let state := { base.reifyState with sig := base.problem.sig }
  let result ← translateFrom sources config fixedLevels state base.problem.facts (preserveAccepted := true)
  return { result with problem := { result.problem with datatypes := base.problem.datatypes } }

private def targetedPremises (first : Translation) (selected : Array Source)
    (fixedLevels : List Name) (model? : Option (Output × String)) : MetaM (Array Source) :=
  TargetedEnrichment.collect first.problem selected
    (first.rejected.foldl (fun set (name, _) => set.insert name) {}) fixedLevels model?

/-- Retry only failed polymorphic premises against the checked input. Keep
the original rejections for diagnostics and later refinement. A concrete
instance does not replace the full statement of the source theorem. -/
def Translation.recoverRejected (base : Translation) (sources : Array Source)
    (collected : Std.HashSet Name) (config : ReifyConfig) (fixedLevels : List Name) :
    MetaM Translation := do
  if base.rejected.isEmpty then return base
  let rejected := base.rejected.foldl (fun names (n, _) => names.insert n) ({} : Std.HashSet Name)
  let candidates := sources.filter fun s =>
    s.role == .axiom && s.proof?.isSome && collected.contains s.name &&
    rejected.contains s.name && s.statement.consumeMData.isForall &&
    !base.problem.facts.any (fun f => f.name == s.name && f.statement == s.statement)
  if candidates.isEmpty then return base
  let budget ← Export.SearchBudget.create 1600
  let some augmented ← budget.run (do
    let extras ← TargetedEnrichment.collect base.problem candidates rejected fixedLevels
      (instancesOnly := true)
    if extras.isEmpty then return base
    base.enrich extras config fixedLevels) | return base
  let added := augmented.problem.facts.extract base.problem.facts.size augmented.problem.facts.size
  if added.isEmpty then return base
  trace[vampire.routes] "IR specialized rejected premises: {added.map (·.name)}"
  return { augmented with rejected := base.rejected }

/-- Recover checked consequences of selected existential facts whose
conjunction the initial export could not expose. Extend the existing
signature without changing any accepted source or the negated goal. -/
private def recoverExistentialConjuncts (translation : Translation) (sources : Array Source)
    (collected : Std.HashSet Name) (config : ReifyConfig) (fixedLevels : List Name) : MetaM Translation := do
  let candidates := sources.filter fun source =>
    collected.contains source.name && ConsequenceProjection.eligible source &&
      (translation.rejected.any (·.1 == source.name) ||
        translation.problem.facts.any fun fact => fact.name == source.name &&
          ConsequenceProjection.opaqueConclusion translation.problem.sig fact.body)
  if candidates.isEmpty then return translation
  let budget ← Export.SearchBudget.create 1200
  let mut names := sources.foldl (fun set source => set.insert source.name) ({} : Std.HashSet Name)
  let mut extras := #[]
  for source in candidates do
    if extras.size >= 12 || (← budget.exhausted) then break
    let some projected ← budget.run (ConsequenceProjection.derive source) | continue
    for extra in projected do
      if extras.size >= 12 then break
      unless names.contains extra.name do
        extras := extras.push extra
        names := names.insert extra.name
  if extras.isEmpty then return translation
  let some augmented ← budget.run (translation.enrich extras config fixedLevels) | return translation
  let added := augmented.problem.facts.extract translation.problem.facts.size augmented.problem.facts.size
  for fact in added do
    trace[vampire.routes] "IR recovered an existential conjunct as {fact.name}: {fact.statement}"
  return { augmented with rejected := translation.rejected }

/-- Translate facts into one IR problem with a shared signature
(`translateInOrder`). A ground term becomes an instance of a parametric atom
only if that atom exists when the term is reified (`IsMulCommutative ↥S` of a
hypothesis is the premise's `fun S => IsMulCommutative ↥S` at `S`), so the
quantified sources are reified first; the facts keep their order. If that
rejects the negated goal or a ground fact, the given order is translated as
well and used if it rejects fewer. -/
def translate (sources : Array Source) (config : ReifyConfig := {}) (fixedLevels : List Name := [])
    : MetaM Translation := do
  -- Also a binder inside: the `∃ b, (a, b) ∈ R ∧ …` of an instantiated
  -- `SetRel.mem_comp` gives the family `fun b => (a, b) ∈ R` that a
  -- hypothesis `(a, b) ∈ R` must be an instance of.
  let quantified (s : Source) := s.statement.consumeMData.isForall ||
    (s.statement.find? fun e => e.isLambda || (e.isForall && e.bindingBody!.hasLooseBVars)).isSome
  let reordered := sources.filter quantified ++ sources.filter (!quantified ·)
  if reordered.map (·.name) == sources.map (·.name) then
    return ← translateInOrder sources config fixedLevels
  let saved ← saveState
  let restore (t : Translation) : Translation :=
    let index (f : Fact) := (sources.findIdx? (·.name == f.name)).getD sources.size
    { t with problem := { t.problem with
        facts := t.problem.facts.qsort fun a b => index a < index b } }
  let cost (t : Translation) : Nat × Nat × Nat :=
    let rejected (p : Source → Bool) :=
      (sources.filter fun s => p s && t.rejected.any (·.1 == s.name)).size
    (rejected (·.role == .negatedConjecture), rejected (!quantified ·), t.rejected.size)
  let first ← try some <$> translateInOrder reordered config fixedLevels
    catch ex => if ex.isInterrupt || ex.isRuntime then throw ex else pure none
  if let some t := first then
    -- The given order is translated too only if the reordered one lost the
    -- negated goal or a fact without binders: a second translation of every
    -- fact is expensive, and the order matters most for those.
    let (t₁, t₂, _) := cost t
    if t.rejected.isEmpty || (t₁ == 0 && t₂ == 0) then return restore t
  let afterFirst ← saveState
  saved.restore
  let given ← translateInOrder sources config fixedLevels
  let some t := first | return given
  let ((g₁, g₂, g₃), (t₁, t₂, t₃)) := (cost given, cost t)
  if g₁ < t₁ || (g₁ == t₁ && (g₂ < t₂ || (g₂ == t₂ && g₃ < t₃))) then return given
  afterFirst.restore
  return restore t

/-- Vampire options for a rendering that declares datatypes: structural
induction, and no exhaustiveness axiom, which would mention the destructors
Vampire introduces (replay has no meaning for them; induction subsumes it). -/
def datatypeArguments (output : Output) : Array String :=
  if output.datatypes.isEmpty then #[]
  else #["--induction", "struct", "--term_algebra_exhaustiveness_axiom", "off"]

/-- Vampire options that make it print a proof with the replay certificates the
decoder reads. -/
def proofArguments (_dialect : Dialect) : Array String :=
  #["--proof", "tptp_ac", "--replay", "on", "--proof_extra", "replay",
    "--skolemization", "syntactic", "--newcnf", "off"]

/-- The SZS status reported in Vampire's output, if any. -/
def szsStatus? (stdout : String) : Option String :=
  stdout.splitOn "\n" |>.findSome? fun line =>
    match line.splitOn "SZS status " with
    | [_, rest] => (rest.splitOn " ").head?
    | _ => none

/-- The SZS status of Vampire's output. Outside the portfolio, Vampire prints
none when it reaches its time limit; that reads as `Timeout`. -/
def searchStatus (stdout : String) : String :=
  (szsStatus? stdout).getD <|
    if (stdout.splitOn "Termination reason: Time limit").length > 1 then "Timeout" else "Unknown"

/-- Statuses that come with a refutation. -/
def refutationStatuses : List String := ["Unsatisfiable", "Theorem", "ContradictoryAxioms"]

private def proverFailedMessage : String := "vampire: prover process failed"

/-- A portfolio worker can finish its search but fail to open the scratch
file used to return the result to the parent. The announcement alone carries
no verdict and cannot be decoded as a proof. -/
private def lostPortfolioOutput (stdout : String) : Bool :=
  (szsStatus? stdout).isNone &&
    stdout.contains "found proof, printing to ".toSlice &&
    stdout.contains "...printing failed.".toSlice

/-- Run Vampire on a TPTP problem and return its standard output. The problem
goes to stdin. Lean's cancellation and a wall-clock deadline beyond the time
limit stop Vampire and its portfolio workers (`runProcess`); a missed deadline
reads as SZS status `Timeout`. Without `extraArgs`, no proof is printed.
With `vampire.outputPath` set, the problem is saved there (with `tag` before
the extension, to keep the renderings of one call apart) and Vampire's output
beside it, with `.out` appended. The time limit is in milliseconds (0 means
unlimited); Vampire receives it in deciseconds. -/
def runVampire (executable text : String) (timeLimitMs : Nat := 10000)
    (extraArgs : Array String := #["--proof", "off"]) (tag : String := "")
    (allowLostPortfolioOutput : Bool := false)
    (report? : Option FailureReport.Recorder := none) (route : String := "search")
    (feedback : Bool := false) (feedbackKeys? : Option String := none) : CoreM String := do
  let base := vampire.outputPath.get (← getOptions)
  let path? : Option System.FilePath := if base.isEmpty then none
    else if tag.isEmpty then some base
    else
      let file : System.FilePath := base
      some (file.withExtension s!"{tag}.{file.extension.getD "p"}")
  if let some path := path? then
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (text ++ "\n")
  let aware := feedback && vampire.terminationAwareFeedback.get (← getOptions)
  let protocol := if aware then some "2" else if feedback then some "1" else none
  let start ← IO.monoMsNow
  let output ← FailureReport.stage report? route .process <| runProcess {
      cmd := executable
      env := #[("VAMPIRE_HAMMER_FEEDBACK", protocol),
               ("VAMPIRE_HAMMER_FEEDBACK_SYMBOLS", if aware then feedbackKeys? else none)]
      args := #["--input_syntax", "tptp", "--time_limit",
        if timeLimitMs == 0 then "0" else s!"{SearchClock.proverDeciseconds timeLimitMs}d"] ++ extraArgs }
    (text ++ "\n") (proverDeadline timeLimitMs)
  VampireHammer.timingLog s!"PROVER {tag} {(← IO.monoMsNow) - start}ms"
  trace[vampire.timing] "Vampire{if tag.isEmpty then "" else s!" ({tag})"}: {(← IO.monoMsNow) - start} ms"
  let verdict? := if report?.isSome || output.exitCode != 0 then some (searchStatus output.stdout)
    else none
  if let some verdict := verdict? then
    FailureReport.noteSearchVerdict report? verdict
  if let some path := path? then
    IO.FS.writeFile (path.toString ++ ".out") output.stdout
  if output.exitCode != 0 && verdict? == some "Unknown" &&
      !(allowLostPortfolioOutput && lostPortfolioOutput output.stdout) then
    let diagnostic := if output.stderr.trimAscii.isEmpty then output.stdout else output.stderr
    let message := diagnostic.trimAscii.toString
    FailureReport.stage report? route .process <|
      throwError "{proverFailedMessage}: {executable} exited with code {output.exitCode}{if message.isEmpty then "" else s!"\n{message}"}"
  return output.stdout

/-- Decode Vampire's output for `problem`, rendered as `output`. -/
def decodeProof (problem : Problem) (output : Output) (stdout : String) :
    IO (Except String Proof.DecodedProof) := do
  let dynlib ← defaultParserDynlib
  match ← parseVampireTSTPText dynlib.toString stdout with
  | .error e => return .error s!"cannot parse Vampire's proof: {e}"
  | .ok file => return do
    let items ← Proof.items file
    Proof.decodeItems problem output items

/-- Vampire can print TFF proofs as FOF when the problem's sorts appear only
as vacuous binders or as bare Boolean variables. A tautology with a Boolean
argument makes the sort visible to the proof printer and retains binder types. -/
private def typedProofRendering (problem : Problem) (dialect : Dialect) :
    MetaM (Problem × Output) := do
  let predicate := mkApp (mkConst ``id [Level.one]) (mkSort .zero)
  let proof ← withLocalDeclD `p (mkSort .zero) fun p =>
    mkLambdaFVars #[p] (mkApp (mkConst ``Iff.rfl) (mkApp predicate p))
  let symbol := problem.sig.consts.size
  let decl : ConstDecl := {
    name := "proof_type_marker", tyParams := 0, type := .arrow .prop .prop
    interp := some { value := predicate } }
  let sig := { problem.sig with consts := problem.sig.consts.push decl }
  let p := Tm.app (.const symbol []) (.bvar 0)
  let body := Tm.app (.builtin .all [.prop])
    (.lam .prop (Tm.mkAppN (.builtin .iff []) #[p, p]))
  let fact : Fact := {
    name := `proof_type_marker, role := .axiom, body, statement := ← inferType proof, proof? := some proof }
  let problem := { problem with sig, facts := problem.facts.push fact }
  match problem.toTPTP dialect with
  | .ok output => return (problem, output)
  | .error error => throwError "vampire: cannot retain proof binder types: {error}"

/-- Retry an undecodable FOF proof from a first-order typed rendering. -/
private def decodeSearchProof (problem : Problem) (output : Output) (stdout : String)
    (retry? : Option (Output → MetaM String)) : MetaM (Problem × Output × Proof.DecodedProof) := do
  match ← decodeProof problem output stdout with
  | .ok decoded => return (problem, output, decoded)
  | .error error =>
    let untypedBinders := (stdout.splitOn "\n").any (·.startsWith "fof(") &&
      ((stdout.splitOn "! [").length > 1 || (stdout.splitOn "? [").length > 1)
    if let some retry := retry? then
      if !output.dialect.higherOrder && untypedBinders then
        trace[vampire.routes] "retrying the {output.dialect} proof with explicit binder types"
        let (problem, output) ← typedProofRendering problem output.dialect
        let typed ← retry output
        if refutationStatuses.contains (searchStatus typed) then
          match ← decodeProof problem output typed with
          | .ok decoded => return (problem, output, decoded)
          | .error error => throwError "vampire: {error}"
    throwError "vampire: {error}"

/-- Vampire options for a proof the IR replay supports. `naming` is the
formula-naming threshold. Outside the feedback probe AVATAR stays on in every dialect: the replay binds
split atoms and checks the SAT trail. A split component over a type variable
is a type quantifier inside a formula, outside the IR's rank-1 fragment; the
decoder keeps such a component out of the IR, and the replay binds the atom to
`∀ ᾱ, component` in Lean (`Proof.Step.avatarComponent?`). -/
def replayArguments (options : Options) (dialect : Dialect) (abstraction : Bool := false)
    (datatypes : Bool := false) (feedback : Bool := false) : Array String :=
  let extra := (vampire.irOptions.get options).splitOn " " |>.filter (· ≠ "") |>.toArray
  let explicitExt := (Array.range extra.size).reverse.findSome? fun i =>
    if extra[i]! == "--func_ext" || extra[i]! == "-fe" then extra[i + 1]? else none
  let retryExt := abstraction && explicitExt.isNone
  let functionExt := explicitExt <|> if retryExt then some "abstraction" else none
  let naming := toString (vampire.irNaming.get options)
  -- Every dialect uses Vampire's portfolio on the available cores (Vampire
  -- picks a higher-order schedule for THF). Scheduled strategies decode their
  -- own options, so the replay requirements are forced again inside every worker.
  -- During the probe keep predicates that could connect to missing premises.
  -- Maximal-literal selection allows backward resolution from a negative goal.
  -- AVATAR component clauses can lose the goal ancestry used by the sampler.
  let probe := if feedback then
      #[("unused_predicate_definition_removal", "off"), ("selection", "0"), ("avatar", "off")]
    else #[]
  let forced := "proof=tptp_ac:replay=on:skolemization=syntactic:shuffle_input=off:newcnf=off" ++
    ":proof_extra=replay:naming=" ++ naming ++
    String.join (probe.toList.map fun (name, value) => s!":{name}={value}") ++
    (if let some mode := functionExt then ":func_ext=" ++ mode else "") ++
    (if datatypes then ":induction=struct:term_algebra_exhaustiveness_axiom=off" else "")
  let portfolio := if vampire.use_portfolio.get options then
      #["--mode", "portfolio", "--cores",
        toString (Export.Internal.Processors.portfolioWorkers options),
        "--shuffle_input", "off", "--shuffle_on_schedule_repeats", "off",
        "--forced_options", forced]
    else #[]
  -- `abstraction`: extensionality by abstraction, for the retry of a
  -- higher-order search that gave up (see `refuteMainGoal`).
  let extensionality := if retryExt then #["--func_ext", "abstraction"] else #[]
  let induction := if datatypes then
      #["--induction", "struct", "--term_algebra_exhaustiveness_axiom", "off"] else #[]
  portfolio ++ proofArguments dialect ++ extensionality ++ induction ++ #["--naming", naming] ++
    (probe.flatMap fun (name, value) => #[s!"--{name}", value]) ++ extra

/-! ## Tactics -/

syntax irFact := "*" <|> term
syntax irFacts := " [" irFact,* "]"
syntax irUnfold := atomic(" (" &"unfold") " := " "[" ident,* "]" ")"
syntax irDefeq := atomic(" (" &"defeq") " := " "[" ident,* "]" ")"
/-- `(name := value)` sets the option `vampire.name` for this call:
`(timeLimit := 20)`, `(directProof := false)`, `(executable := "…")`. -/
syntax irOption := atomic(" (" ident " := " (num <|> str <|> ident) ")")
/-- `(unfold := [f, g])` unfolds definitions throughout the premises;
`(defeq := [f])` adds the definitional equations of `f`; any other
`(name := value)` sets the option `vampire.name`. -/
syntax irSetting := irUnfold <|> irDefeq <|> irOption
/-- `only`: the supplied facts alone, without the automatically added ones
(`vampire.onlyFacts`); without a fact list, no hypotheses either. -/
syntax irOnly := &" only"

/-- Log the TPTP problem that the IR export produces for the goal. -/
syntax (name := vampireIRExport) "vampire_export" (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic
/-- Export the goal through the IR, run Vampire, and log its SZS status. -/
syntax (name := vampireIRStatus) "vampire_status" (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic
/-- Export the goal through the IR, run Vampire, decode and validate its proof. -/
syntax (name := vampireIRDecode) "vampire_decode" (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic
/-- Prove the goal with Vampire: premise collection, export through the IR,
search, decoding, validation and replay. Without a fact list, all
propositional hypotheses are used (`[*]`). -/
syntax (name := vampireIR) "vampire" (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic

/-- Find a proof and suggest a checked, solver-free replay. -/
syntax (name := vampireIRSuggest) "vampire?" (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic
/-- Replay saved TSTP certificates relative to this Lean file. With no
certificates, only the Lean-side proof procedures are available. -/
syntax (name := vampireIRReplay) "vampire_replay" (ppSpace str)* (irOnly)? (irSetting)* (irFacts)? (irSetting)* : tactic

private def resolveNames (ids : Array Ident) : TacticM (Array Name) :=
  ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id

private partial def collectHintNames (names : Array Name) (term : Syntax) : Array Name :=
  if term.isIdent then names.push term.getId else term.getArgs.foldl collectHintNames names

/-- The premise request of a call. Without a fact list, every hypothesis
(none with `only`). -/
def requestOf (facts? : Option (TSyntax ``irFacts)) (settings : Array (TSyntax ``irSetting))
    (only : Bool := false) : TacticM Premise.Request := do
  let mut request : Premise.Request := {}
  match facts? with
  | none => request := { request with localHypotheses := !only }
  | some stx =>
    let `(irFacts| [$facts,*]) := stx | throwUnsupportedSyntax
    for fact in facts.getElems do
      match fact with
      | `(irFact| *) => request := { request with localHypotheses := true }
      | `(irFact| $t:term) => request := { request with terms := request.terms.push t }
      | _ => throwUnsupportedSyntax
  for setting in settings do
    match setting with
    | `(irSetting| (unfold := [$ids,*])) =>
      request := { request with unfold := request.unfold ++ (← resolveNames ids.getElems) }
    | `(irSetting| (defeq := [$ids,*])) =>
      request := { request with defeq := request.defeq ++ (← resolveNames ids.getElems) }
    | _ => pure ()
  return request

/-- Run `k` with the options a call sets: `only`, and `(name := value)` for a
registered option `vampire.name`. -/
def withCallOptions (only : Bool) (settings : Array (TSyntax ``irSetting)) (k : TacticM α) :
    TacticM α := do
  let mut options ← getOptions
  for setting in settings do
    let `(irSetting| ($key:ident := $value)) := setting | continue
    -- `timeout` is the older spelling of `timeLimit`.
    -- Option names and Boolean values in a tactic quotation can carry the
    -- calling macro's scopes. Strip them before looking up the option.
    let field := key.getId.eraseMacroScopes
    let field := if field == `timeout then `timeLimit else field
    let name := `vampire ++ field
    let some decl := (← getOptionDecls).find? name
      | throwErrorAt key "unknown setting `{key.getId}`: there is no option `{name}`"
    let value : DataValue ← match decl.defValue, value.raw with
      | .ofBool _, .ident _ _ v _ =>
        let v := v.eraseMacroScopes
        if v == `true then pure (.ofBool true) else if v == `false then pure (.ofBool false)
        else throwErrorAt value "`{key.getId}` expects `true` or `false`"
      | .ofNat _, stx => match stx.isNatLit? with
        | some n => pure (.ofNat n)
        | none => throwErrorAt value "`{key.getId}` expects a number"
      | .ofString _, stx => match stx.isStrLit? with
        | some text => pure (.ofString text)
        | none => throwErrorAt value "`{key.getId}` expects a string"
      | _, _ => throwErrorAt value "`{key.getId}` cannot be set in a call"
    options := options.insert name value
  -- The keyword wins over a contrary `(onlyFacts := false)`.
  if only then options := options.setBool `vampire.onlyFacts true
  withOptions (fun _ => options) k

/-- The enrichment's view of a base collection. Labels follow the
conventions the enrichment and fact reporting use. -/
private def baseFacts (collection : Premise.Collection) : Export.Internal.BaseFacts :=
  let label : Premise.Origin → String
    | .negatedGoal => Export.Internal.negatedGoalLabel
    | .hypothesis name => s!"lctxLem {name}"
    | .hint text => s!"❰{text}❱"
    | .specialized label discovered =>
      if discovered then s!"bridge {label}" else s!"specialized {label}"
    | .equation decl index => s!"defeq {index} {decl}"
  let lemma (proof type : Expr) (label : String) (params : Array Name) : Lemma :=
    ⟨⟨proof, type, .leaf label⟩, params⟩
  let inhabitant (hint : Premise.DataHint) := lemma hint.value hint.type s!"❰{hint.label}❱" hint.levelParams
  { lemmas := collection.premises.map fun p => lemma p.proof p.statement (label p.origin) p.levelParams
    inhabitants := collection.inhabitants.map inhabitant
    hintInhabitants := collection.hintInhabitants.map inhabitant
    hintValues := collection.data.filterMap fun hint =>
      if hint.type.isForall then none else some (hint.value, s!"❰{hint.label}❱", hint.levelParams)
    witnesses := collection.data.map fun hint =>
      { value := hint.value, type := hint.type, params := hint.levelParams, label := s!"❰{hint.label}❱" } }

/-- The preparation that the wide and alternative routes of one prepared goal
share (`refuteMainGoal`): the collected premises with their bridge lemmas,
and the enrichment that does not depend on the instance mode
(`Export.Internal.EnrichParts`). The focused route keeps its own: it is
rolled back, with the messages of its premise collection, when it fails. -/
structure GoalCache where
  premises : IO.Ref (Option (Premise.Collection × Array Premise.Premise))
  parts : IO.Ref (Option Export.Internal.EnrichParts)

def GoalCache.new : IO GoalCache := return { premises := ← IO.mkRef none, parts := ← IO.mkRef none }

/-- Discard entries populated during an export whose Lean state was restored. -/
private def GoalCache.clear (cache : GoalCache) : IO Unit := do
  cache.premises.set none
  cache.parts.set none

/-- Whether the collected premises mention no metavariable (`GoalCache`). -/
private def premisesClosed (collection : Premise.Collection) (specialized : Array Premise.Premise) :
    Bool :=
  let exprs := (collection.premises ++ specialized).flatMap (fun p => #[p.proof, p.statement]) ++
    (collection.inhabitants ++ collection.hintInhabitants ++ collection.data).flatMap
      (fun h => #[h.value, h.type])
  exprs.all (!·.hasMVar)

/-- Inspect named theorem statements without elaborating arbitrary hints
twice. The ordinary collection remains responsible for actual proof terms,
local shadowing, and diagnostics. -/
private def goalHints (request : Premise.Request) : TacticM (Array Lemma) := do
  let mut hints := #[]
  let lctx ← getLCtx
  let localHint? (decl : LocalDecl) : MetaM (Option Lemma) := do
    let type ← instantiateMVars decl.type
    unless UnfoldingPlan.applicationCandidate type && (← isProp type) do return none
    return some ⟨⟨decl.toExpr, type, .leaf s!"lctxLem {decl.userName}"⟩, #[]⟩
  for term in request.terms do
    unless term.raw.isIdent do continue
    if let some decl := lctx.findFromUserName? term.raw.getId then
      unless request.localHypotheses do
        if let some hint ← localHint? decl then hints := hints.push hint
      continue
    let some name ← (try some <$> resolveGlobalConstNoOverload term catch _ => pure none) | continue
    let some info := (← getEnv).find? name | continue
    unless ← isProp info.type do continue
    let (proof, type, params) := Premise.constantPremise info
    hints := hints.push (⟨⟨proof, type, .leaf s!"❰{name}❱"⟩, params⟩ : Lemma)
  if request.localHypotheses then
    for decl in lctx do
      unless decl.isImplementationDetail do
        if let some hint ← localHint? decl then hints := hints.push hint
  return hints

/-- The premises of a refutation of the main goal, given `negatedGoal : ¬ goal`
in the local context: the base collection, enriched (`enrichFacts`).
Also returns the closed inhabitants that hints supplied. -/
private def plannedSources (request : Premise.Request) (negatedGoal : FVarId) (plan : UnfoldingPlan.Plan)
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none) (focused : Bool := false)
    (cache? : Option GoalCache := none)
    (report? : Option FailureReport.Recorder := none) (route : String := "wide route")
    (selectedOut? : Option (IO.Ref (Array Source)) := none) :
    TacticM (Array Source × Array Expr × UnfoldingPlan.Plan) := do
  let opaqueSets := !vampire.irSetsAsPredicates.get (← getOptions)
  let cache? := if focused then none else cache?
  let (collection, lemmas) ← withOptions (·.setBool `vampire.opaqueSets opaqueSets) do
    let onlyFacts := vampire.onlyFacts.get (← getOptions)
    let cached ← match cache? with
      | some cache => cache.premises.get
      | none => pure none
    let (collection, specialized) ← match cached with
      | some premises => pure premises
      | none => do
        let (collection, specialized) ← FailureReport.stage report? route .premiseSelection do
          let collection ← Premise.collect request negatedGoal
          let .app _ target ← negatedGoal.getType | throwError "expected a negated goal"
          let specialized ← liftMetaM <| Export.BridgeLemmas.collect collection.premises target
            (← Term.getDeclName?) (!onlyFacts)
          let specialized ← if vampire.irAlignDefinitions.get (← getOptions) then do
              let extra ← Export.QuantifiedIff.collect collection.premises target
              pure (specialized ++ extra.filter fun p => !specialized.any (·.origin == p.origin))
            else pure specialized
          pure (collection, specialized)
        if let some cache := cache? then
          if premisesClosed collection specialized then
            cache.premises.set (some (collection, specialized))
        pure (collection, specialized)
    if let some out := selectedOut? then
      out.set ((baseFacts collection).lemmas.map Source.ofLemma)
    let premises := if focused then collection.premises.filter fun premise =>
        match premise.origin with
        | .hint label => !specialized.any (·.origin == .specialized label false)
        | _ => true
      else collection.premises
    let base := baseFacts { collection with premises := premises ++ specialized }
    let (lemmas, _) ← FailureReport.stage report? route .premiseNormalization <|
      Export.Internal.enrichFacts base negatedGoal
        (constructorProjections := true) (focused := focused) (parts? := cache?.map (·.parts))
    -- Naming a theorem alone cannot unlock the local arguments' laws.
    if onlyFacts && request.localHypotheses && !focused then
      let options ← getOptions
      let mut extended := lemmas
      if vampire.projectLocalInstances.get options then
        extended := extended ++ (← Export.Internal.selectedInstanceLaws (← Term.getDeclName?))
      if vampire.projectLocalStructures.get options then
        extended := extended ++ (← Export.Internal.selectedRecordLaws (← Term.getDeclName?))
      return (collection, extended)
    pure (collection, lemmas)
  let (plan, lemmas) ← FailureReport.stage report? route .premiseNormalization <|
    withOptions (·.setBool `vampire.opaqueSets opaqueSets) do
      plan.sources lemmas (← negatedGoal.getType) focused
  if let some out := lemmasOut? then out.set lemmas
  let inhabitants := collection.inhabitants.filterMap fun hint =>
    if hint.type.isForall || !hint.levelParams.isEmpty then none else some hint.value
  let sources := lemmas.map Source.ofLemma
  let options ← getOptions
  if vampire.onlyFacts.get options && vampire.irConstructorWitness.get options then
    let selected := (baseFacts collection).lemmas.map Source.ofLemma
    let budget ← Export.SearchBudget.create 450
    if let some (extra, values) ← budget.run (ConsequenceProjection.witnesses selected) then
      if !extra.isEmpty then
        trace[vampire.routes] "exposed {extra.size} selected witness consequences"
        return (sources ++ extra, inhabitants ++ values, plan)
  return (sources, inhabitants, plan)

/-- Inspect the premises of an already introduced goal, without translating it. -/
def goalSources (request : Premise.Request) (negatedGoal : FVarId) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none) (focused : Bool := false)
    (cache? : Option GoalCache := none)
    (report? : Option FailureReport.Recorder := none) (route : String := "wide route")
    (selectedOut? : Option (IO.Ref (Array Source)) := none) :
    TacticM (Array Source × Array Expr) := do
  let plan := { (← UnfoldingPlan.forGoal (← goalHints request) request.unfold) with opened := definitions }
  let (sources, inhabitants, _) ← plannedSources request negatedGoal plan lemmasOut? focused cache?
    report? route selectedOut?
  return (sources, inhabitants)

private def vampireExecutable : TacticM String := do
  let configured := vampire.executable.get (← getOptions)
  if configured.isEmpty then defaultVampireExecutable else pure configured

/-- Before generating laws, simplify quantifiers over domains that Lean
can prove empty. Check each distinct domain once per export, starting with
the goal. Unknown domains keep the usual deferred inhabitation handling. -/
def simplifyEmptySources (sources : Array Source) (inhabitants : Array Expr := #[])
    (heartbeats : Nat := 1200) : MetaM (Array Source) := do
  let budget ← Export.SearchBudget.create heartbeats
  let result ← budget.run do
    let mut domains := #[]
    let mut seen : Std.HashSet Expr := {}
    for goal in [true, false] do
      for source in sources do
        if (source.role == .negatedConjecture) != goal then continue
        for domain in EmptyDomains.binderTypes source.statement do
          let domain := domain.consumeMData
          if domain.isSort || domain.hasMVar || seen.contains domain then continue
          seen := seen.insert domain
          unless ← isProp domain do domains := domains.push domain
    if domains.isEmpty then return sources
    let roots := inhabitants ++ sources.flatMap fun s => #[s.statement] ++ s.proof?.toArray
    let excluded ← Export.Internal.onlyExcludedProofs roots (keepNonemptyInstances := true)
    withErasedFVars excluded do
      let evidence : Replay.Inhabitants := {
        hints := inhabitants, budget := ← IO.mkRef 64,
        candidates := ← Export.Internal.localWitnessCandidates }
      let mut theorems : SimpTheorems := {}
      let mut found := false
      for domain in domains do
        -- A difficult sort should not consume the whole allowance.
        let attempt ← Export.SearchBudget.create 200
        let some (some proof) ← attempt.run (withoutModifyingState do
            if (← Replay.inhabitant? domain evidence).isSome then return none
            EmptyDomains.searchEmpty? domain) | continue
        trace[vampire.routes] "Lean proved {domain} empty before export"
        for eq in ← EmptyDomains.emptinessEquations domain proof do
          theorems ← theorems.add (.other `emptyDomain) #[] eq
        if (← getEnv).contains `IsEmpty then
          let inst ← mkAppM `IsEmpty.mk #[proof]
          let eq ← mkAppM ``eq_true #[inst]
          theorems ← theorems.add (.other `emptyDomain) #[] eq
        found := true
      unless found do return sources
      let context ← Simp.mkContext { maxSteps := 512 } #[theorems] (← getSimpCongrTheorems)
      let mut simplified := #[]
      for source in sources do
        let (r, _) ← simp source.statement context
        if source.role == .axiom && r.expr.isConstOf ``True then continue
        let proof? ← source.proof?.mapM fun proof => do
          if let some eq := r.proof? then mkEqMP eq proof else pure proof
        simplified := simplified.push { source with statement := r.expr, proof? }
      return simplified
  return result.getD sources

/-- TPTP assumes every sort has a value. An axiom with an empty domain
in its universal prefix is vacuous in Lean, but can give Vampire a spurious
refutation. Check again at rendering because grounding can specialize a
polymorphic domain to an empty type. Never discard the negated goal. -/
private def omitVacuousAxioms (problem : Problem) : MetaM Problem := do
  let budget ← Export.SearchBudget.create 250
  let mut known : Std.HashMap Expr Bool := {}
  let mut facts := #[]
  for fact in problem.facts do
    let mut statement := fact.statement.consumeMData
    let mut vacuous := false
    while fact.role == .axiom && statement.isForall do
      let domain := statement.bindingDomain!.consumeMData
      statement := statement.bindingBody!.consumeMData
      -- A missing Nonempty instance says nothing about emptiness. Only
      -- ask for positive evidence in the surrounding Lean context.
      if domain.hasLooseBVars || domain.hasMVar || domain.isSort then continue
      unless known.contains domain do
        let empty? ← budget.run <| withoutModifyingState do
          if ← isProp domain then return false
          unless (← EmptyDomains.emptyProof? domain).isSome do return false
          -- A local witness and an emptiness hypothesis can both be
          -- present. Dropping the latter would hide a contradiction.
          let evidence : Replay.Inhabitants := {
            candidates := ← Export.Internal.localWitnessCandidates, budget := ← IO.mkRef 64 }
          return (← Replay.inhabitant? domain evidence).isNone
        known := known.insert domain (empty?.getD false)
      if known.getD domain false then
        vacuous := true
        break
    if vacuous then
      trace[vampire.routes] "omitted {fact.name}: universally quantified over an empty domain"
    else
      facts := facts.push fact
  return { problem with facts }

/-- Render a problem in the most restrictive dialect. If none can express it
and it contains conditionals, which Vampire's THF lacks, render it again with
conditionals as an axiomatized constant (`Problem.withIteAxioms`). Returns
the problem that was rendered, for decoding and replay. -/
def renderProblem (problem : Problem) (datatypes : Bool := false) : MetaM (Problem × Output) := do
  let withDatatypes (problem : Problem) : MetaM Problem := do
    let found ← if datatypes then Datatypes.detect problem else pure #[]
    return { problem with datatypes := found }
  let filtered ← Replay.withOnlyProofLocals problem #[] (omitVacuousAxioms problem)
  let problem ← withDatatypes filtered
  match problem.toTPTPAuto with
  | .ok output => return (problem, output)
  | .error e =>
    unless problem.facts.any (·.body.usesIte) do
      throwError "vampire: no TPTP dialect can express the problem:\n{e}"
    let encoded ← withDatatypes (← problem.withIteAxioms)
    match encoded.toTPTPAuto with
    | .ok output => return (encoded, output)
    | .error e => throwError "vampire: no TPTP dialect can express the problem:\n{e}"

/-- Run `k` in the main goal's context extended by `negatedGoal : ¬ goal`. -/
private def withNegatedGoal (k : Expr → Expr → TacticM α)
    (report? : Option FailureReport.Recorder := none) : TacticM α := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← FailureReport.stage report? "goal preparation" .preparation do
      let target ← instantiateMVars (← goal.getType)
      unless ← isProp target do throwError "vampire: the goal is not a proposition"
      pure target
    withLocalDeclD `negatedGoal (mkNot target) fun h => k target h

-- Checkpoint optional preprocessing inside the caller's Lean deadline.
private def exportCheckpoint (heartbeats : Nat) (action : TacticM α) : TacticM (Option α) := do
  Core.checkSystem "staged export"
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let allowance := if context.maxHeartbeats == 0 then heartbeats * 1000 else
    min (heartbeats * 1000) ((context.initHeartbeats + context.maxHeartbeats - start) / 2)
  if allowance == 0 then return none
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let value ← withTheReader Core.Context (fun context =>
        { context with initHeartbeats := start, maxHeartbeats := allowance }) do
        let value ← action
        Core.checkSystem "staged export"
        pure value
      Core.checkSystem "staged export"
      return some value)
    fun error => do
      unless error.isMaxHeartbeat do throw error
      saved.restore (restoreInfo := false)
      Core.checkSystem "staged export"
      return none

/-- Introduce the main goal's binders (`GoalPreparation`). Returns the
resulting unfolding plan and the request with the introduced
hypotheses as goal premises. -/
private def prepareMainGoal (request : Premise.Request)
    (root := true)
    (report? : Option FailureReport.Recorder := none) : TacticM (UnfoldingPlan.Plan × Premise.Request) :=
  FailureReport.stage report? "goal preparation" .preparation do
    let goal ← getMainGoal
    let (goal, laws) ← goal.withContext do
      let target := (← instantiateMVars (← goal.getType)).consumeMData
      unless (request.localHypotheses || !request.terms.isEmpty) &&
          request.terms.size ≤ 16 do return (goal, #[])
      unless vampire.exposeGoalBinders.get (← getOptions) do return (goal, #[])
      let some property ← Export.CompositionLaws.candidateHead? target | return (goal, #[])
      let saved ← saveState
      let exposure ← try
        let result ← exportCheckpoint 2000 do
          let some stages ← Export.CompositionLaws.stages? target | return none
          let mut selected := #[]
          for term in request.terms do
            -- Ordinary hint elaboration will handle arbitrary terms and
            -- report their errors against the original request.
            unless term.raw.isIdent do continue
            let (proof, type, params) ← Premise.elabHint term
            if Export.CompositionLaws.isPropertyFact property type then
              selected := selected.push (⟨⟨proof, type, .leaf ""⟩, params⟩ : Lemma)
          if request.localHypotheses then
            let mut scanned := 0
            for decl in ← getLCtx do
              if scanned ≥ 64 || selected.size ≥ 16 then break
              scanned := scanned + 1
              if !decl.isImplementationDetail && Export.CompositionLaws.isPropertyFact property decl.type then
                selected := selected.push ⟨⟨decl.toExpr, decl.type, .leaf ""⟩, #[]⟩
          Export.CompositionLaws.prepare? property target stages selected
        pure result.join
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure none
      finally
        saved.restore
      let some (exposed, laws) := exposure | return (goal, #[])
      return (← goal.replaceTargetDefEq exposed, laws)
    let (request, plan) ← goal.withContext do
      let hints ← goalHints request
      let opts ← getOptions
      let mut request := request
      if root && request.unfold.isEmpty && request.defeq.isEmpty &&
          vampire.irAlignDefinitions.get opts && vampire.unfoldingPlan.get opts &&
          SourceNormalization.unfoldMode opts == .plan then
        let target := (← instantiateMVars (← goal.getType)).consumeMData
        let budget ← Export.SearchBudget.create 1500
        if vampire.irEquationClosure.get opts then
          if let some (some name) ← budget.run (UnfoldingPlan.recursiveGoalHead? target) then
            trace[vampire.routes] "inferred equations for {name}"
            request := {request with defeq := #[name]}
        if request.defeq.isEmpty && !hints.isEmpty then
          if let some (some name) ← budget.run (UnfoldingPlan.linkedWrapper? target hints) then
            trace[vampire.routes] "inferred unfolding of {name}"
            request := {request with unfold := #[name]}
      return (request, ← UnfoldingPlan.forGoal hints request.unfold)
    let (binders, prepared, plan) ← GoalPreparation.introduceFirstOrderGoal goal plan
    let mut prepared := prepared
    let mut binders := binders
    for law in laws do
      let (id, body) ← (← prepared.assert (Name.mkSimple law.deriv.toString) law.type law.proof).intro1
      prepared := body
      binders := binders.push id
    replaceMainGoal [prepared]
    return (plan, { request with goalBinders := request.goalBinders ++ binders })

private def AlignmentContext.iterate (ctx : AlignmentContext) (base : Translation)
    (config : ReifyConfig) (selected : Array Source) (originalSize : Nat) : MetaM Translation := do
  let mut normalized := #[]
  let mut goals := #[]
  let mut rest := #[]
  for fact in base.problem.facts, i in [:base.problem.facts.size] do
    let source : Source :=
      {name := fact.name, statement := fact.statement, role := fact.role, proof? := fact.proof?}
    if fact.role == .negatedConjecture then goals := goals.push source
    else if i >= originalSize && fact.statement.consumeMData.isAppOf ``Not then
      normalized := normalized.push source
    else rest := rest.push source
  let found ← Discovery.run selected (goals ++ normalized ++ rest) ctx.fixedLevels
    (planning? := some { plan := ctx.plan, labels := ctx.labels
                         alignedGoals := normalized.foldl (fun names s => names.insert s.name) {} })
  if found.facts.isEmpty then return base
  let extended ← base.enrich found.facts config ctx.fixedLevels
  logTranslation ctx.route "discovery" (base.problem.facts.size + found.facts.size) extended
  return {extended with rejected := base.rejected ++ extended.rejected}

private def AlignmentContext.enrich (ctx : AlignmentContext) (base : Translation)
    (config : ReifyConfig) : MetaM Translation := do
  unless ctx.enabled (← getOptions) base.problem do return base
  FailureReport.stage ctx.report? ctx.route .definitionAlignment do
    let extra ← ctx.discover base.problem
    if extra.isEmpty then return base
    let enriched ← base.enrich extra config ctx.fixedLevels
    logTranslation ctx.route "alignment" (base.problem.facts.size + extra.size) enriched
    for (name, reason) in enriched.rejected do
      trace[vampire] "vampire: dropped alignment fact {name}: {reason}"
    return { enriched with rejected := base.rejected ++ enriched.rejected }

private partial def reflexiveFact (body : Tm) : Bool :=
  match body.getAppFnArgs with
  | (.builtin .all _, #[.lam _ body]) => reflexiveFact body
  | (.builtin .eq _, #[left, right]) | (.builtin .iff _, #[left, right]) => left == right
  | _ => false

private def pruneAssertions (problem : Problem) : Problem := Id.run do
  let mut seen : Std.HashSet (Array Expr × Tm) := {}
  let mut facts := #[]
  for fact in problem.facts do
    if fact.role == .axiom then
      let key := (fact.tyParams.map (·.2), fact.body)
      if reflexiveFact fact.body || seen.contains key then continue
      seen := seen.insert key
    facts := facts.push fact
  return { problem with facts }

private partial def usedSymbols (term : Tm) (found : Std.HashSet Nat := {}) : Std.HashSet Nat :=
  match term with
  | .const index _ => found.insert index
  | .app fn arg => usedSymbols arg (usedSymbols fn found)
  | .lam _ body => usedSymbols body found
  | _ => found

/-- Report what was actually rendered, after instance specialization,
monomorphization, and assertion pruning. -/
private def reportRendering (log? : Option RouteLog) (route : String) (problem : Problem) (output : Output) : MetaM Unit := do
  unless ← isTracingEnabledFor `vampire.routes do return
  let rendered := output.facts.map fun (name, index) => (name, problem.facts[index]!)
  routeMessage log? m!"{route} received {rendered.size} assertions: {rendered.map fun (name, fact) =>
    s!"{name} = {fact.name}"}"
  for (name, fact) in rendered do
    if let .str _ label := fact.name then
      unless label.startsWith "specialized " || label.startsWith "bridge " do continue
      routeMessage log? m!"{route} sent {fact.name} as {name}: {fact.statement}"
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    if rendered.any (fun (_, fact) => fact.role == .negatedConjecture &&
        fact.proof?.any (· == decl.toExpr)) then continue
    let statements := rendered.filter fun (_, fact) =>
      fact.proof?.any (fun proof => proof.getAppFn == decl.toExpr) && fact.role == .axiom
    if statements.isEmpty then
      routeMessage log? m!"{route} omitted local hypothesis {decl.userName} as an assertion"
    for (name, fact) in statements do
      let symbols := usedSymbols fact.body
      let opaqueTerms := output.symbols.filterMap fun (symbol, index, _) =>
        if symbols.contains index && problem.sig.consts[index]!.opaqueApplication then some symbol else none
      if opaqueTerms.isEmpty then
        routeMessage log? m!"{route} exported {decl.userName} as {name}"
      else
        routeMessage log? m!"{route} exported {decl.userName} as {name} with opaque terms {opaqueTerms}"

/-- The message of an export that lost the negated goal. -/
private def goalDroppedMessage : String := "vampire: the export dropped the negated goal"

/-- A local assumption can reduce to `False` through a projection, e.g.
membership in a bottom presieve. A negated equality can be refutable by
reflexivity. Check these conversions in Lean before exporting them. -/
private def foldDefinitionalFact (source : Source) : MetaM Source := do
  if source.role == .axiom && source.statement.isApp && source.proof?.any (·.isFVar) then
    let budget ← Export.SearchBudget.create 192
    let folded ← budget.run <| withNewMCtxDepth do
      if (← whnfD source.statement).isConstOf ``False then
        return {source with statement := mkConst ``False}
      return source
    return folded.getD source
  unless source.role == .negatedConjecture do return source
  let some proof := source.proof? | return source
  let .app (.const ``Not _) target := source.statement.headBeta.consumeMData | return source
  let some (_, lhs, rhs) := target.eq? | return source
  if lhs == rhs || lhs.hasMVar || rhs.hasMVar then return source
  unless lhs.isApp || rhs.isApp do return source
  let budget ← Export.SearchBudget.create 192
  let folded ← budget.run <| withNewMCtxDepth do
    unless ← withTransparency .default (isDefEq lhs rhs) do return source
    let statement := mkNot (← mkEq lhs lhs)
    unless ← isDefEq (← inferType proof) statement do return source
    trace[vampire] "IR goal equality has definitionally equal sides"
    return {source with statement}
  return folded.getD source

/-- When a selected equivalence relates two quantified propositions, a
repeated block can serve as one predicate in the focused problem. This
avoids Skolemizing a shared index type which may be empty in Lean.
Keep the full bodies in the wide export. -/
private def sharedQuantifiers (sources : Array Source) : MetaM (Array Expr) := do
  let quantified (e : Expr) := e.isForall || e.isAppOf ``Exists
  let some goal := sources.find? (·.role == .negatedConjecture) | return #[]
  let some (lhs, rhs) := goal.statement.not?.bind (·.iff?) | return #[]
  unless quantified lhs || quantified rhs do return #[]
  let outer ← getLCtx
  let rec keys (e : Expr) (fuel : Nat) : MetaM (Array Expr) := do
    let fuel + 1 := fuel | return #[]
    unless quantified e do return #[]
    let key := Reify.quantifierKey e (!outer.contains ·)
    let .forallE n d b bi := e | return #[key]
    let rest ← withLocalDecl n bi d fun x => keys (b.instantiate1 x) fuel
    return if b.hasLooseBVar 0 then #[key] ++ rest else rest
  let goalKeys := (← keys lhs 4) ++ (← keys rhs 4)
  let mut seen := goalKeys
  let mut repeated := #[]
  let mut candidates := #[]
  for s in sources do
    unless s.role == .axiom do continue
    let some (l, r) := s.statement.getForallBody.iff? | continue
    unless quantified l || quantified r do continue
    let found ← forallTelescope s.statement fun _ body => do
      let some (l, r) := body.iff? | return #[]
      return (← keys l 4) ++ (← keys r 4)
    for key in found do
      if seen.contains key && !repeated.contains key then repeated := repeated.push key
    seen := seen ++ found
    -- If the entire equivalence is the conclusion of a selected rule,
    -- Vampire needs to prove the rule's guards. Naming even a single
    -- shared quantified side avoids Skolemizing that side twice.
    let same := l == lhs && r == rhs || l == rhs && r == lhs
    if same || (quantified l && quantified r && found.any goalKeys.contains) then
      candidates := candidates ++ found
  return repeated.filter candidates.contains

/-- Collect, translate and render the problem for the negated goal `h`.
Throws `goalDroppedMessage` if the negated goal cannot be translated with the
other facts: without it, the problem has no refutation to find. -/
private def exportGoalOnce (request : Premise.Request) (h : Expr) (plan : UnfoldingPlan.Plan)
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none)
    (variantsOut? : Option (IO.Ref (Array (Problem × Output))) := none) (profile : ExportProfile := .wide)
    (cache? : Option GoalCache := none)
    (report? : Option FailureReport.Recorder := none) (route : String := "wide route")
    (selectedOut? : Option (IO.Ref (Array Source)) := none) :
    TacticM (Translation × Output × Array Expr) := do
  let focused := profile != .wide
  let lemmasRef ← match lemmasOut? with
    | some ref => pure ref
    | none => IO.mkRef #[]
  let selectedOut? ← if focused && selectedOut?.isNone then some <$> IO.mkRef #[] else pure selectedOut?
  let (sources, inhabitants, plan) ← plannedSources request h.fvarId! plan lemmasRef focused cache?
    report? route selectedOut?
  let sources ← if !focused then pure sources else
    match selectedOut? with
    | some selected => ProofSelectorProjection.encode sources (← selected.get)
    | none => pure sources
  let labels : Std.HashMap Name DTr := (← lemmasRef.get).foldl
    (fun m l => m.insert (Source.ofLemma l).name l.deriv) {}
  let options ← getOptions
  let instances := profile != .base && vampire.irInstances.get options
  let monomorphize := vampire.irInstanceMode.get options == "monomorphize"
  let compact := profile == .focused && vampire.irInstanceMode.get options == "specialize"
  let fixedLevels ← Term.getLevelNames
  -- Focused facts also use the same constructor reductions before packing
  -- dependent terms or generating equations with a folded left side.
  let mode := SourceNormalization.unfoldMode options
  let sources ← FailureReport.stage report? route .premiseNormalization do
    let sources ← if mode != .perFact then sources.mapM fun source => do
        return { source with statement := ← UnfoldingPlan.reduceConstructorFact source.statement }
      else pure sources
    let sources ← sources.mapM fun source => liftMetaM (foldDefinitionalFact source)
    let sources ← if focused then pure sources
      else sources.mapM fun source => liftMetaM (SubtypeProjection.encodeGoal source)
    liftMetaM <| simplifyEmptySources sources inhabitants
  -- The collected premises and hypotheses, before any generated law.
  let collected : Std.HashSet Name := sources.foldl (fun set source => set.insert source.name) {}
  let (sources, inhabitants) ← FailureReport.stage report? route .premiseNormalization do
    let sources := sources ++ (← Structures.nonemptyLaws sources) ++ (← Structures.relationIntros sources)
    -- Laws of the structures and sets the problem mentions (`IR/Structures`).
    -- The datatype laws, whose induction laws are instantiated at the goal's
    -- motives (generalizing the hypotheses that mention the induction
    -- variable), also on the focused route and with `only`: induction is the
    -- one way to reason about a recursive datatype.
    let datatypeLaws ← Datatypes.laws sources
    let inductionLaws := datatypeLaws.filter fun law =>
      match law.name with
      | .str _ "induction_law" => true
      | _ => false
    let inductionInstances ← Instances.motiveInstances sources fixedLevels (laws := inductionLaws)
    -- `Nat.rec` speaks of `Nat.zero` and `Nat.succ n`, the premises of `0` and
    -- `n + 1`: with instances, the bridges between them are axioms, rendered
    -- also without a datatype declaration.
    let inductionInstances := if inductionInstances.isEmpty then #[] else
      inductionInstances ++ (datatypeLaws.filter (·.role == .bridge)).map fun bridge =>
        { bridge with role := .axiom, name := bridge.name.appendAfter "_fact" }
    let sources ← if focused then pure (sources ++ inductionInstances)
      else pure <|
      sources ++ (← Structures.structureLaws sources) ++ (← Structures.introLaws sources) ++
      datatypeLaws ++ (← Datatypes.sumFacts sources) ++
      (← Structures.constructorEquations sources) ++ (← Structures.numeralFacts sources) ++
      inductionInstances
    let sources ← if focused || vampire.irSetsAsPredicates.get options then pure sources
      else pure (sources ++ (← Structures.setLaws sources))
    -- `grind` mode: one reducible normal form for every fact, the generated
    -- laws included, before anything is instantiated or translated.
    let sources ← if mode != .grind then pure sources else sources.mapM fun source => do
      return { source with statement := ← (try SourceNormalization.unfoldReducible source.statement
                                            catch _ => pure source.statement) }
    let sources := sources ++ (← Datatypes.packedEqualityFacts sources)
    let (inversionFacts, inversionWitnesses) ← liftMetaM do
      unless vampire.onlyFacts.get options do return ← IndexedInversion.derive sources
      let roots := inhabitants ++ sources.flatMap (fun source => #[source.statement] ++ source.proof?.toArray)
      withErasedFVars (← Export.Internal.onlyExcludedProofs roots) (IndexedInversion.derive sources)
    let sources := sources ++ inversionFacts
    let inhabitants := inhabitants ++ inversionWitnesses
    pure (sources, inhabitants)
  let (sources, unguardedGoals) ← FailureReport.stage report? route .grounding do
    -- Relativize indexed domains before instance grounding can drop their binders.
    let (sources, unguardedGoals) ← if !focused then DependentTypingGuards.encode sources collected
      else pure (sources, #[])
    let sources ← if !focused && vampire.irGuardedCarriers.get options then GuardedCarriers.encode sources
      else pure sources
    -- Premises with binders the IR cannot quantify over (dependent instance
    -- binders, type families) are instantiated, the laws included.
    let sources ← if instances then
      Instances.groundUnrepresentable sources fixedLevels (mode := vampire.irGroundingMode.get options)
      else pure sources
    -- Goal-local type families are encoded through their packed fibers.
    let sources ← Fibers.encode sources
    -- Type binders behind term binders become type parameters.
    let sources ← sources.mapM fun source => do
      try Instances.hoistTypeBinders source catch _ => pure source
    let sources ← if instances && monomorphize then
        Instances.monomorphize sources fixedLevels (typeFallback := collected.contains)
      else pure sources
    let sources ← profile.normalizeInstances sources fixedLevels collected.contains
    let sources ← if !focused && vampire.irGuardedCarriers.get options then
        GuardedCarriers.comparisonBridges sources
      else pure sources
    pure (sources, unguardedGoals)
  -- Specializing constants to their ground instances would hide the
  -- problem's operations from the polymorphic facts in the equations mode.
  let erasedInstances := instances && !monomorphize && !compact && vampire.irEraseInstanceSorts.get options
  let namedQuantifiers ← if focused && vampire.irAlignDefinitions.get options then do
      let budget ← Export.SearchBudget.create 300
      pure ((← budget.run (sharedQuantifiers sources)).getD #[])
    else pure #[]
  let config : ReifyConfig := { specializeInstances := instances && (monomorphize || compact)
                                opaqueSets := !vampire.irSetsAsPredicates.get options
                                erasedInstances, namedQuantifiers }
  let translation ← FailureReport.stage report? route .translation do
    let translation ← translate sources config fixedLevels
    let bridges ← if focused then pure #[] else SubtypeProjection.operationBridges sources collected
    let properties ← if vampire.irGuardedCarriers.get options then do
        let budget ← Export.SearchBudget.create 1500
        pure ((← budget.run (SubtypeProjection.observedProperties sources)).getD #[])
      else pure #[]
    let additional := unguardedGoals ++ bridges ++ properties
    let translation ← if additional.isEmpty then pure translation else do
      -- Add the exact original unguarded proposition and the operation
      -- bridges without perturbing the checked signature.
      let extended ← translation.enrich additional config fixedLevels
      pure { extended with rejected := translation.rejected ++ extended.rejected }
    logTranslation route "initial" (sources.size + additional.size) translation
    for (name, reason) in translation.rejected do
      trace[vampire.routes] "{route} dropped {name} during export: {reason}"
      logWarning m!"vampire: dropped {name}: {reason}"
    let goals := sources.filterMap fun source =>
      if source.role == .negatedConjecture then some source.name else none
    if let some (name, reason) := translation.rejected.find? (goals.contains ·.1) then
      throwError "{goalDroppedMessage} ({name}): {reason}"
    let translation ← if instances && !monomorphize then
        translation.recoverRejected sources collected config fixedLevels
      else pure translation
    recoverExistentialConjuncts translation sources collected config fixedLevels
  let alignment : AlignmentContext := { profile, plan, labels, fixedLevels, report?, route }
  let finish (problem : Problem) : TacticM (Translation × Output) := do
    let base := { translation with problem }
    let enriched ← alignment.enrich base config
    let enriched ← if profile == .wide && instances && !monomorphize &&
        vampire.irIterativeDiscovery.get options && vampire.irAlignDefinitions.get options then
      alignment.iterate enriched config (sources.filter fun s => collected.contains s.name)
        base.problem.facts.size
    else pure enriched
    let render (input : Translation) := do
      let (problem, output) ← renderProblem (if focused then pruneAssertions input.problem else input.problem)
      pure ({ input with problem }, output)
    FailureReport.stage report? route .rendering do
      try render enriched catch error =>
        if error.isInterrupt || error.isRuntime || enriched.problem.facts.size == problem.facts.size then throw error
        trace[vampire] "vampire: rendering alignment facts failed: {error.toMessageData}"
        render base
  -- TF1/TH1 omits Lean universe constraints. Mixed-universe proofs still
  -- require independent ground reproof with Lean-compatible instances.
  let p := translation.problem
  let levels ← FailureReport.stage report? route .grounding p.sortLevels
  -- The datatype laws are never rendered: they do not make a problem mixed.
  let mixed := !p.facts.all (fun fact => fact.role == .law || fact.tyParams.isEmpty) &&
    !levels.all (· == Level.one)
  let ground (select : Fact → Bool := fun _ => true) : MetaM Problem :=
    FailureReport.stage report? route .grounding (p.monomorphize fixedLevels (select := select))
  let (translation, output) ← if !mixed then finish p
    else if vampire.irGroundUniverses.get options then do
      trace[vampire] "vampire: sorts at levels {levels}: ground instances of polymorphic facts"
      finish (← ground)
    else do
      let primary ← if vampire.irEraseUniverses.get options then do
          trace[vampire.routes] "{route} erasing universe constraints for polymorphic search"
          finish p
        else
          finish (← ground (fun fact => !fact.universeFree fixedLevels))
      -- The ground problem as a second variant: either can be the better
      -- search (TH1 is weaker than TH0 and its first-order encoding, while
      -- the ground instances may miss the ones a proof needs).
      if let some out := variantsOut? then
        try
          let (variant, output) ← finish (← ground)
          out.modify (·.push (variant.problem, output))
        catch error =>
          if error.isInterrupt || error.isRuntime then throw error
          trace[vampire] "vampire: no ground variant: {error.toMessageData}"
      pure primary
  return (translation, output, inhabitants)

/-- `exportGoalOnce`. If the export drops the negated goal, the problem is
exported again without the unfolding plan: the plan's expansions are the
usual reason a goal no longer fits the other facts. If the goal is still
dropped, the export fails rather than search a problem without a goal. -/
private def exportGoal (request : Premise.Request) (h : Expr) (plan : UnfoldingPlan.Plan)
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none)
    (variantsOut? : Option (IO.Ref (Array (Problem × Output))) := none) (profile : ExportProfile := .wide)
    (cache? : Option GoalCache := none)
    (report? : Option FailureReport.Recorder := none) (route : String := "wide route")
    (selectedOut? : Option (IO.Ref (Array Source)) := none) :
    TacticM (Translation × Output × Array Expr) := do
  let run (report? : Option FailureReport.Recorder) : TacticM (Translation × Output × Array Expr) := do
    let saved ← saveState
    try exportGoalOnce request h plan lemmasOut? variantsOut? profile cache? report? route selectedOut?
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      unless (← error.toMessageData.toString).startsWith goalDroppedMessage &&
          SourceNormalization.unfoldMode (← getOptions) == .plan do
        throw error
      let messages := (← getThe Core.State).messages
      saved.restore
      if let some cache := cache? then cache.clear
      modifyThe Core.State fun s => { s with messages }
      trace[vampire.routes] "{route}: {error.toMessageData}; exporting again without the unfolding plan"
      withOptions (·.setBool `vampire.unfoldingPlan false) <|
        exportGoalOnce request h plan lemmasOut? variantsOut? profile cache? report? route selectedOut?
  if let some report := report? then
    FailureReport.withScope report fun scope => run (some scope)
  else
    run none

/-- Run an observational action on the prepared goal, then restore the goal. -/
private def observePreparedGoal (command : String) (request : Premise.Request)
    (k : Premise.Request → Expr → UnfoldingPlan.Plan → FailureReport.Recorder → TacticM Unit) :
    TacticM Unit :=
  FailureReport.withReport (heading := s!"{command}: failed") fun report => do
    let saved ← saveState
    try
      let (plan, request) ← prepareMainGoal request (report? := some report)
      withNegatedGoal (fun _ h => k request h plan report) (report? := some report)
    finally
      let messages := (← getThe Core.State).messages
      saved.restore
      modifyThe Core.State fun s => { s with messages }

/-- The first-order encoding of a higher-order problem (`IR/Encoding`), as a
second attempt, if `vampire.irEncoding` is set. -/
def encodedAttempt? (problem : Problem) (output : Output) : MetaM (Option (Problem × Output)) := do
  unless output.dialect.higherOrder && vampire.irEncoding.get (← getOptions) do return none
  let tryEncoding (encode : Problem → MetaM (Option Problem)) : MetaM (Option (Problem × Output)) := do
    let some encoded ← (try encode problem catch error => do
        if error.isRuntime || error.isInterrupt then throw error
        trace[vampire] "vampire: no first-order encoding: {error.toMessageData}"
        pure none) | return none
    let dialect := if encoded.facts.any (·.tyParams.size > 0) then Dialect.tf1 else .tf0
    match encoded.toTPTP dialect with
    | .ok output => return some (encoded, output)
    | .error e =>
      trace[vampire] "vampire: the first-order encoding is not {dialect}: {e}"
      return none
  if let some attempt ← tryEncoding Encoding.encode then return some attempt
  unless Encoding.usesPropData problem do return none
  let budget ← Export.SearchBudget.create 2000
  return (← budget.run (tryEncoding Encoding.encodeWithPropSort)).join

/-- The datatype pass of a first-order rendering: the same problem in the
same dialect, declaring its datatypes (`IR/Datatypes.lean`), which also turns
on Vampire's structural induction. It races the plain rendering rather than
replacing it, since induction changes, and may slow, the search of every
problem that mentions a datatype. `none` without `vampire.datatypes` or
datatypes that the rendering declares. -/
def datatypeAttempt? (problem : Problem) (output : Output) : MetaM (Option (Problem × Output)) := do
  unless vampire.datatypes.get (← getOptions) && !output.dialect.higherOrder do return none
  let datatypes ← Datatypes.detect problem
  if datatypes.isEmpty then return none
  let problem := { problem with datatypes }
  match problem.toTPTP output.dialect with
  | .ok rendering =>
    if rendering.datatypes.isEmpty then return none
    return some (problem, rendering)
  | .error e =>
    trace[vampire] "vampire: no datatype rendering in {output.dialect}: {e}"
    return none

/-- The message of a search that the search clock ran out on. -/
private def budgetExhaustedMessage : String := "vampire: the search budget is exhausted"

private def noProofMessage (dialect : Dialect) (status : String) : String :=
  s!"vampire: Vampire did not find a proof ({dialect}, SZS status {status})"

/-- Whether a failed search used up its time: Vampire's timeout (or a missed
deadline) or an exhausted search clock, rather than an early end such as a
finite model or `GaveUp`. -/
private def searchTimedOut (error : Exception) : MetaM Bool := do
  let message ← error.toMessageData.toString
  return message.startsWith budgetExhaustedMessage ||
    ["SZS status Timeout", "SZS status ResourceOut"].any fun status =>
      (message.splitOn status).length > 1

/-- Whether an attempt failed in its search (no refutation, or no time left)
rather than after Vampire found a refutation (decoding, ground export,
validation or replay). -/
private def searchFailed (error : Exception) : MetaM Bool := do
  let message ← error.toMessageData.toString
  return message.startsWith budgetExhaustedMessage ||
    message.startsWith proverFailedMessage ||
    message.startsWith "vampire: Vampire did not find a proof"

/-- Whether a replay failure lost a refutation that is sound only for nonempty
sorts: Skolemization lifting an existential out of a disjunction, `rectify`
dropping a vacuous quantifier, or a difference witness. With sorts lacking
inhabitation evidence, the same refutation replays under `Nonempty`
assumptions (`replayAssumingInhabitants`); failing that, the retry
(`refuteWithAssumptions`) searches again under them. -/
private def lostForInhabitants (error : Exception) : IO Bool := do
  let message ← error.toMessageData.toString
  let mentions (s : String) := (message.splitOn s).length > 1
  return mentions "could not prenex" || mentions "(rectify) proving" ||
    mentions "for a difference witness"

/-- Replay `decoded` again, assuming `Nonempty τ` for each of `types` (sorts
without inhabitation evidence), and discharge each assumption the proof uses by
proving its empty case in Lean (`EmptyDomains.discharge`); unused ones are
dropped. The refutation Vampire found stays valid, since Vampire's domains are
nonempty: only the Skolem witnesses need an element. None if the replay or an
empty case fails. -/
private def replayAssumingInhabitants (problem : Problem) (output : Output)
    (decoded : Proof.DecodedProof) (fixedLevels : List Name) (inhabitants : Array Expr)
    (types : Array Expr) (log? : Option RouteLog := none) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let root ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let mut chain := #[]
    let mut current := root.mvarId!
    for type in types do
      let (inner, assumed) ← EmptyDomains.assume current type
      chain := chain.push (current, type, assumed)
      current := inner
    let proof ← current.withContext <|
      Replay.replay problem output decoded fixedLevels inhabitants
    current.assign proof
    let cited := (decoded.steps.filterMap (·.fact?)).toList.eraseDups.toArray
    let inputs := cited.filterMap fun i => do
      let fact ← problem.facts[i]?
      let proof ← fact.proof?
      let levels := (collectLevelParams {} proof).params
      if levels.all fixedLevels.contains && !proof.hasMVar then some proof else none
    let preserve := inputs
    let inputs := if inputs.size ≤ 16 && inputs.any (!·.isFVar) then inputs else #[]
    for (outer, type, assumed) in chain.reverse do
      if let some _ ← EmptyDomains.discharge outer type assumed (inputs := inputs) (preserve := preserve) then
        routeMessage log? m!"the empty case of {type} is not closed in Lean"
        saved.restore
        return none
    return some (← instantiateMVars root)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    routeMessage log? m!"replay under Nonempty {types} failed: {error.toMessageData}"
    saved.restore
    return none

/-- Remember terminal model verdicts for byte-identical input with identical
solver options during one prepared goal. A longer allowance can change a
timeout or an incomplete search, so those results are always searched again. -/
private abbrev ModelVerdicts := IO.Ref (Std.HashMap (String × Array String) String)

/-- The decoded focused refutation directed a full ground search that timed
out. Save its input and the Lean state needed to check the resulting proof. -/
private structure FocusedGroundRetry where
  timedOutMs : Nat
  saved : Meta.SavedState
  run : SearchClock → MetaM Expr

-- The focused Lean state is rolled back on failure. Only names and weights
-- cross that boundary, never expressions, clause text or solver assertions.
private inductive ProbeState where
  | pending
  | attempted
  | failed (verdict : String) (evidence? : Option (Nat × Std.HashMap Name Nat))

private structure ClauseProbe where
  executable : String
  cap : Nat
  state : IO.Ref ProbeState

/-- Record the status immediately after the failed probe. A later direct
proof can bypass retrieval and should still count in a paired comparison. -/
private def recordFeedback (probe : ClauseProbe) (problem : Problem) (output : Output)
    (status stdout : String) (aware : Bool) : MetaM Unit := do
  let sample := ClauseFeedback.evidence problem output stdout aware (FailureReport.isModelVerdict status)
  let evidence? := if sample.protocol == 0 then none else some (sample.clues, sample.weights)
  probe.state.set (.failed status evidence?)
  unless (← IO.getEnv "VAMPIRE_TIMING_LOG").isSome do return
  let entry := Json.mkObj [
    ("status", toJson status), ("strategy", toJson (if aware then "termination" else "current")),
    ("protocol", toJson sample.protocol), ("clues", toJson sample.clues),
    ("keys", toJson sample.weights.size), ("productive", toJson sample.productive),
    ("unresolved", toJson sample.unresolved)]
  VampireHammer.timingLog s!"FEEDBACK\t{entry.compress}"

/-- Search, decode, validate and replay one rendering of the problem: a proof
of `False`. Each search draws its time from `clock`. A higher-order search
starts with the alternate strategy (extensionality by abstraction) if
`alternate`; the other one is its retry after `GaveUp`. -/
private partial def refuteRendering (executable : String) (problem : Problem) (output : Output)
    (inhabitants : Array Expr) (fixedLevels : List Name) (route : String) (clock : SearchClock)
    (models : ModelVerdicts) (report : FailureReport.Recorder)
    (log? : Option RouteLog := none) (alternate : Bool := false)
    (groundRetry? : Option (IO.Ref (Option FocusedGroundRetry)) := none)
    (timeout? : Option (IO.Ref (Option Nat)) := none)
    (probe? : Option ClauseProbe := none) (initialSearchCap? : Option Nat := none)
    (modelOut? : Option (IO.Ref (Option String)) := none) : MetaM Expr := do
    let route := s!"{route}/{output.dialect}"
    reportRendering log? route problem output
    let options ← getOptions
    let probe? ← probe?.filterM fun probe => do
      let .pending ← probe.state.get | return false
      probe.state.set .attempted
      return true
    let executable := (probe?.map (·.executable)).getD executable
    let aware := probe?.isSome && vampire.terminationAwareFeedback.get options
    let arguments (output : Output) (abstraction : Bool) :=
      replayArguments options output.dialect abstraction (datatypes := !output.datatypes.isEmpty)
        (feedback := probe?.isSome)
    let search (clock : SearchClock) (output : Output) (abstraction : Bool)
        (recordTimeout : Bool := true) : MetaM String := do
      if let .replay entries _ := report.certificates then
        let some entry := Certificates.find? entries output.text | do
          FailureReport.record (some report) route .unavailableCertificate
          throwError "vampire_replay: no saved proof for this export ({hash output.text})"
        let stdout := if (szsStatus? entry.stdout).isSome then entry.stdout
          else "% SZS status Unsatisfiable\n" ++ entry.stdout
        FailureReport.noteSearchVerdict (some report) (searchStatus stdout)
        return stdout
      let extraArgs := arguments output abstraction
      let query := (output.text, extraArgs)
      if let some verdict := (← models.get)[query]? then
        FailureReport.record (some report) route (.status verdict none)
          (original := noProofMessage output.dialect verdict)
        routeMessage log? m!"{route} reused SZS status {verdict} for identical input and options"
        return s!"% SZS status {verdict}"
      let limit? ← clock.available
      if !limit?.all (· ≥ SearchClock.minSearchMs) then
        let message := s!"{budgetExhaustedMessage} ({output.dialect})"
        FailureReport.record (some report) route (.budget (limit?.getD 0)) (original := message)
        throwError message
      let tag := (if probe?.isSome then "feedback-" else "") ++ s!"{output.dialect}-{hash output.text % 100000}"
      let portfolio := (Array.range extraArgs.size).reverse.findSome? (fun i =>
        if extraArgs[i]! == "--mode" || extraArgs[i]! == "-m" then extraArgs[i + 1]? else none)
      let portfolio := portfolio == some "portfolio" || portfolio == some "casc"
      let feedbackKeys? := if aware then ClauseFeedback.symbolFilter? problem output else none
      let run (limit? : Option Nat) (args : Array String) (tag : String) (portfolio : Bool) :=
        clock.timed <| runVampire executable output.text (limit?.getD 0)
          (extraArgs := args) (tag := tag) (allowLostPortfolioOutput := portfolio)
          (report? := some report) (route := route) (feedback := probe?.isSome)
          (feedbackKeys? := feedbackKeys?)
      let mut stdout ← run limit? extraArgs tag portfolio
      let mut allowance := limit?
      if portfolio && lostPortfolioOutput stdout then
        FailureReport.record (some report) route .solverOutput
        if ← clock.canSearch then
          routeMessage log? m!"{route} retrying without portfolio after Vampire lost its worker output"
          allowance ← clock.available
          stdout ← run allowance (extraArgs ++ #["--mode", "vampire"]) (tag ++ "-single") false
      let verdict := searchStatus stdout
      if recordTimeout then
        if let some timeout := timeout? then
          timeout.set (if verdict == "Timeout" then allowance else none)
      unless refutationStatuses.contains verdict do
        let detail := String.intercalate "\n" <| (stdout.splitOn "\n").filter fun line =>
          line.startsWith "% Killed after the wall-clock deadline" ||
          line.startsWith "% Termination reason:" || line.startsWith "% User error:"
        FailureReport.record (some report) route (.status verdict allowance) detail
          (original := noProofMessage output.dialect verdict)
      if refutationStatuses.contains verdict then
        report.certificates.remember output.text stdout
      if FailureReport.isModelVerdict verdict then
        models.modify (·.insert query verdict)
      return stdout
    let initialSearch (clock : SearchClock) : MetaM String := do
      let first := alternate && output.dialect.higherOrder
      let mut stdout ← search clock output first
      let mut status := searchStatus stdout
      -- With its default, Vampire gives up on higher-order goals that need
      -- function extensionality (`(∀ x, f x = g x) → P f → P g`); retry with
      -- extensionality by abstraction. Not the default: its non-ground
      -- `negative_extensionality` steps are printed without a certificate.
      if output.dialect.higherOrder && status == "GaveUp" &&
          arguments output first != arguments output !first && (← clock.canSearch) then
        stdout ← search clock output !first
        status := searchStatus stdout
      unless refutationStatuses.contains status do
        -- Only this first rendering can guide its own focused refinement.
        -- Never reuse the symbols of a later proof-decoding or ground retry.
        if let some capture := modelOut? then
          if FailureReport.isModelVerdict status then capture.set (some stdout)
        if let some probe := probe? then
          recordFeedback probe problem output status stdout aware
        throwError (noProofMessage output.dialect status)
      return stdout
    let stdout ← FailureReport.timed route .search <| routeStage log? route "search" do
      match initialSearchCap? with
      | some cap => clock.slice cap initialSearch
      | none => initialSearch clock
    let retry? ← if ← clock.canSearch then
        pure (some (fun output => search clock output false (recordTimeout := false)))
      else pure none
    let verdict := searchStatus stdout
    let originalInput := output.text
    let (problem, output, decoded) ← FailureReport.stage (some report) route (.decode verdict) <|
      routeStage log? route "proof decoding" <| decodeSearchProof problem output stdout retry?
    -- A typed retry or a proof-directed grounding depends on the
    -- original refutation as well as the final checked instance.
    let accept (proof : Expr) : MetaM Expr := do
      report.certificates.accept originalInput
      if originalInput != output.text then report.certificates.accept output.text
      return proof
    -- A mixed-universe refutation can use incompatible type arguments.
    -- Its occurrences guide matching only. Reprove with Lean-compatible
    -- instances and replay that independent proof.
    if output.dialect.polymorphic then
      let levels ← problem.sortLevels
      unless levels.all (· == Level.one) do
        let occurrences := decoded.groundOccurrences
        let groundExport (candidate : Problem) : MetaM (Problem × Output) := do
          let ground ← candidate.monomorphize fixedLevels (extraGround := occurrences)
          let (ground, groundOutput) ← renderProblem ground (datatypes := !output.datatypes.isEmpty)
          if groundOutput.dialect.polymorphic then
            throwError "vampire: the instances used by the {output.dialect} proof do not make the problem ground"
          return (ground, groundOutput)
        -- The decoded proof informs selection and instantiation only. The
        -- restricted problem must still produce its own checked refutation.
        let cap := min 1000 ((← clock.available).getD 5000 / 5)
        if vampire.irProofDirectedGrounding.get options && cap ≥ SearchClock.minSearchMs then
          if let some candidate := problem.proofInputs? decoded then
            let saved ← saveState
            let budget ← Export.SearchBudget.create 2000
            if let some (ground, groundOutput) ← budget.run
                (FailureReport.timed route (.groundExport verdict) <|
                  routeStage log? route "proof-directed ground export" (groundExport candidate)) then
              match ← observing (clock.slice cap fun slice =>
                refuteRendering executable ground groundOutput inhabitants fixedLevels
                  s!"{route}/ground/cited" slice models report log?) with
              | .ok proof => return ← accept proof
              | .error error =>
                if error.isInterrupt || error.isRuntime then throw error
                routeMessage log? m!"{route} retrying ground export with all premises"
            saved.restore
        let (ground, groundOutput) ← FailureReport.stage (some report) route (.groundExport verdict) <|
          routeStage log? route "ground export" (groundExport problem)
        trace[vampire] "vampire: {output.dialect} proof found; proving its ground instance in {groundOutput.dialect}"
        let proveGround (clock : SearchClock) (timeout? : Option (IO.Ref (Option Nat))) := do
          let proof ← refuteRendering executable ground groundOutput inhabitants fixedLevels s!"{route}/ground"
            clock models report log? (timeout? := timeout?)
          accept proof
        let some groundRetry := groundRetry? | return ← proveGround clock none
        let saved ← saveState
        let timeout ← IO.mkRef none
        try
          return ← proveGround clock (some timeout)
        catch error =>
          if error.isInterrupt || error.isRuntime then throw error
          if let some timedOutMs ← timeout.get then
            groundRetry.set <| some {
              timedOutMs, saved
              run := fun clock => withOptions (fun _ => options) do
                let proof ← refuteRendering executable ground groundOutput inhabitants fixedLevels
                  s!"{route}/ground/outer-retry" clock models report log?
                accept proof }
          throw error
    let replayed ← observing <| routeStage log? route "replay" do
      FailureReport.stage (some report) route (.validation verdict) (decoded.validate problem)
      let proof ← FailureReport.stage (some report) route (.replay verdict) <| try Replay.replay problem output decoded fixedLevels inhabitants
        catch error =>
          if error.isInterrupt || error.isRuntime then throw error
          unless vampire.deferInhabitants.get options && (← lostForInhabitants error) do throw error
          -- Classes (`CompleteLattice ι`) are never the sort of a Skolem
          -- witness; assuming them would only add empty cases.
          let types ← (← Replay.assumptionCandidates problem output inhabitants).filterM fun type =>
            return (← isClass? type).isNone
          routeMessage log? m!"{route} replaying again under Nonempty {types.extract 0 4}"
          if types.isEmpty then throw error
          let some proof ← replayAssumingInhabitants problem output decoded fixedLevels inhabitants
              (types.extract 0 4) log?
            | throw error
          routeMessage log? m!"{route} replayed under Nonempty {types.extract 0 4}"
          pure proof
      routeMessage log? m!"{route} replayed successfully"
      return proof

    match replayed with
    | .ok proof => return ← accept proof
    | .error error =>
      if error.isInterrupt || error.isRuntime then throw error
      let message ← error.toMessageData.toString
      unless output.dialect == .tf1 && vampire.irProofDirectedGrounding.get options &&
          message.contains "no `Nonempty` instance or local value".toSlice do throw error
      let cap := min 1000 ((← clock.available).getD 5000 / 5)
      unless cap ≥ SearchClock.minSearchMs do throw error
      let candidate := (problem.proofInputs? decoded).getD problem
      let budget ← Export.SearchBudget.create 2000
      let some (ground, groundOutput) ← budget.run (do
        let ground ← match ← candidate.closedUnaryInstance? fixedLevels with
          | some instance_ => pure instance_
          | none => do
            -- A vacuous binder may need only a function between two
            -- possibly empty sorts. Ground at the concrete occurrences
            -- of the proof so that replay can construct the function.
            let occurrences := decoded.groundOccurrences
            if occurrences.isEmpty then throwError "no proof instances"
            let ground ← candidate.monomorphize fixedLevels (limit := 4) (rounds := 1)
              (extraGround := occurrences)
            unless ground.facts.size > (candidate.facts.filter (·.tyParams.isEmpty)).size do
              throwError "no matching instances"
            pure ground
        renderProblem ground (datatypes := !output.datatypes.isEmpty)) | throw error
      unless groundOutput.dialect == .tf0 do throw error
      routeMessage log? m!"{route} retrying an independently grounded instance after replay"
      match ← observing (clock.slice cap fun slice =>
        refuteRendering executable ground groundOutput inhabitants fixedLevels
          s!"{route}/ground/replay" slice models report log?) with
      | .ok proof => return ← accept proof
      | .error failure =>
        if failure.isInterrupt || failure.isRuntime then throw failure
        throw error

/-- The time-sliced schedule of sequential search (`vampire.routedSlices`) over
the higher-order attempts `higher` and the first-order attempts `lower` (by
index, in their order). `run i alternate clock` searches attempt `i`; `failed i`
records how it failed.

1. The higher-order attempts get `vampire.sliceHoFirst` percent of the clock.
2. The first-order attempts get `vampire.sliceFo` percent, plus the time the
   first slice left unspent.
3. If every first-order attempt ended early, without using up its time (a
   finite model, `GaveUp`, a failed replay), the higher-order attempts search
   again with the alternate strategy and the rest of the clock. A first-order
   timeout means the remaining time is better left unspent than repeated.

Within a slice the attempts run in order, each with what the previous left. -/
private def slicedAttempts (higher lower : Array Nat) (clock : SearchClock)
    (run : Nat → Bool → SearchClock → MetaM Expr) : MetaM Expr := do
  let options ← getOptions
  let total := (← clock.available).getD 0
  let lowerTimedOut ← IO.mkRef false
  let sequence (indices : Array Nat) (alternate trackTimeout : Bool) (clock : SearchClock) :
      MetaM Expr :=
    Export.Internal.firstSuccessfulMeta <| indices.map fun i => do
      try run i alternate clock
      catch error =>
        if trackTimeout && !error.isInterrupt && !error.isRuntime then
          if ← searchTimedOut error then lowerTimedOut.set true
        throw error
  let failures ← IO.mkRef (#[] : Array MessageData)
  let attempt (phase : String) (action : MetaM Expr) : MetaM (Option Expr) := do
    let saved ← saveState
    try
      let proof ← action
      trace[vampire.routes] "routed slices: {phase} succeeded"
      return some proof
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      saved.restore
      failures.modify (·.push m!"{phase}: {error.toMessageData}")
      trace[vampire.routes] "routed slices: {phase} failed: {error.toMessageData}"
      return none
  -- Slice 1: native higher-order.
  let cap1 := total * vampire.sliceHoFirst.get options / 100
  let before1 := (← clock.available).getD 0
  if cap1 > 0 then
    if let some proof ← attempt s!"higher-order slice ({cap1} ms)"
        (clock.slice cap1 (sequence higher false false)) then
      return proof
  let spent1 := before1 - min before1 ((← clock.available).getD 0)
  -- Slice 2: first-order, with what the first slice left unspent.
  let cap2 := total * vampire.sliceFo.get options / 100 + (cap1 - min cap1 spent1)
  if let some proof ← attempt s!"first-order slice ({cap2} ms)"
      (clock.slice cap2 (sequence lower false true)) then
    return proof
  -- Slice 3: higher-order again, alternate strategy, only after an early end.
  if !(← lowerTimedOut.get) && (← clock.canSearch) then
    let rest := (← clock.available).getD 0
    if let some proof ← attempt s!"alternate higher-order slice ({rest} ms)"
        (sequence higher true false clock) then
      return proof
  throwError m!"vampire: all routed slices failed:\n{MessageData.joinSep (← failures.get).toList m!"\n"}"

/-- Refute one of several renderings of the problem; every search draws from
`clock`. With more than one processor and `vampire.parallel`, the attempts
race (`raceMeta`): the first-order attempts share the processors left by the
higher-order ones (one each) for Vampire's portfolio, and the first proof that
replays wins and stops the others. Each racer may use the whole remaining
allowance; the clock is charged the longest. Otherwise the attempts run in
order: time-sliced (`slicedAttempts`) when there are higher- and first-order
ones and `vampire.routedSlices` is set with a finite clock, else each with
what the previous left. If none succeeds, the first failure after a found
refutation is reported (it says why a proof was lost), else the first
attempt's failure. -/
private def refuteAttempts (attempts : Array (Problem × Output)) (inhabitants : Array Expr)
    (fixedLevels : List Name) (clock : SearchClock) (models : ModelVerdicts)
    (report : FailureReport.Recorder) (route : String := "wide route") : TacticM Expr := do
  let executable ← FailureReport.stage (some report) route .process vampireExecutable
  let options ← getOptions
  let declName := (← Term.getDeclName?).getD .anonymous
  let processors := Export.Internal.Processors.budget options
  let parallel := attempts.size > 1 && processors > 1 && vampire.parallel.get options
  let firstError ← IO.mkRef (none : Option Exception)
  let refutedError ← IO.mkRef (none : Option Exception)
  -- A refutation whose Skolemization needs an element of a type without
  -- inhabitation evidence is lost only for want of `Nonempty`: the remaining
  -- attempts are skipped, so that the retry that assumes it
  -- (`refuteWithAssumptions`) keeps the time.
  let abandoned ← IO.mkRef false
  let logs ← if ← isTracingEnabledFor `vampire.routes then
    attempts.mapM fun _ => some <$> IO.mkRef #[]
  else pure (attempts.map fun _ => none)
  -- Higher-order attempts get one processor each; the first-order ones share
  -- the rest for Vampire's portfolio.
  let higherOrder := (attempts.filter (·.2.dialect.higherOrder)).size
  let firstOrder := attempts.size - higherOrder
  let share := max 1 ((processors - higherOrder) / max 1 firstOrder)
  let run (i : Nat) (alternate : Bool) (clock : SearchClock) : MetaM Expr := do
    let (problem, rendering) := attempts[i]!
    let allocation := if !parallel then processors
      else if rendering.dialect.higherOrder then 1 else share
    if ← abandoned.get then
      throwError "vampire: skipped after a refutation that needs inhabitants"
    try
      withOptions (Export.Internal.Processors.withBudget · allocation) <|
        refuteRendering executable problem rendering inhabitants fixedLevels s!"{route} {i + 1}"
          clock models report logs[i]! alternate
    catch error =>
      if !error.isInterrupt && !error.isRuntime then
        trace[vampire] "vampire: {rendering.dialect} attempt failed in {declName}: {error.toMessageData}"
        if i == 0 && (← firstError.get).isNone then firstError.set (some error)
        if (← refutedError.get).isNone && !(← searchFailed error) then
          refutedError.set (some error)
        if !parallel && vampire.deferInhabitants.get options && (← lostForInhabitants error) &&
            !(← Replay.assumptionCandidates problem rendering inhabitants).isEmpty then
          abandoned.set true
      throw error
  let indices := Array.range attempts.size
  let higher := indices.filter (attempts[·]!.2.dialect.higherOrder)
  let lower := indices.filter (!attempts[·]!.2.dialect.higherOrder)
  let sliced := !parallel && clock.finite && vampire.routedSlices.get options &&
    !higher.isEmpty && !lower.isEmpty
  let result ← observing <| liftMetaM <|
    if parallel then do
      let forks ← clock.fork attempts.size
      try Export.Internal.raceMeta (indices.map fun i => run i false forks[i]!)
      finally clock.settle forks
    else if sliced then
      slicedAttempts higher lower clock run
    else
      Export.Internal.firstSuccessfulMeta (indices.map fun i => run i false clock)
  for log? in logs do
    if let some log := log? then
      for message in ← log.get do
        trace[vampire.routes] message
  match result with
  | .ok proof => return proof
  | .error error =>
    if error.isInterrupt || error.isRuntime then throw error
    throw (((← refutedError.get) <|> (← firstError.get)).getD error)

/-- The attempts for one export: its rendering and variants, the first-order
encoding of each higher-order one (`encodedAttempt?`), and the datatype pass
(`datatypeAttempt?`). -/
private def renderingAttempts (problem : Problem) (output : Output)
    (variants : Array (Problem × Output)) : MetaM (Array (Problem × Output)) := do
  let mut attempts := #[(problem, output)] ++ variants
  for (problem, rendering) in attempts do
    if let some encoded ← encodedAttempt? problem rendering then
      attempts := if vampire.irEncodingFirst.get (← getOptions) then #[encoded] ++ attempts
        else attempts.push encoded
  -- The native rendering can spend the entire serial clock on a weak
  -- approximation (even on successor injectivity). Try the datatype
  -- rendering first in serial search and retain the native fallback.
  if let some datatypeAttempt ← datatypeAttempt? problem output then
    let options ← getOptions
    attempts := if vampire.parallel.get options && Export.Internal.Processors.budget options > 1 then
      attempts.push datatypeAttempt
    else #[datatypeAttempt] ++ attempts
  return attempts

private def refuteTargetedFocus (base : Translation) (output : Output)
    (inhabitants : Array Expr) (selected : Array Source) (config : ReifyConfig)
    (fixedLevels : List Name) (executable : String) (clock : SearchClock)
    (models : ModelVerdicts) (report : FailureReport.Recorder) (stdout? : Option String)
    (initialSearchCap? : Option Nat := none) : TacticM (Option Expr) := do
  let route := "focused targeted route"
  let saved ← saveState
  let targeted ← observing do
    unless ← clock.canSearch do return none
    let some (some (problem, rendering)) ← exportCheckpoint 2000 do
        exportStage route do
          let extras ← targetedPremises base selected fixedLevels (stdout?.map (output, ·))
          if extras.isEmpty then return none
          let enriched ← base.enrich extras config fixedLevels
          logTranslation route "targeted" (base.problem.facts.size + extras.size) enriched
          let added := enriched.problem.facts.extract base.problem.facts.size enriched.problem.facts.size
          if added.isEmpty then return none
          let rendered ← renderProblem enriched.problem
          if rendered.2.text == output.text then return none
          trace[vampire.routes] "{route} added {added.map (·.name)}"
          return some rendered
      | return none
    return some (← refuteRendering executable problem rendering inhabitants fixedLevels route
      clock models report (initialSearchCap? := initialSearchCap?))
  match targeted with
  | .ok (some proof) => return some proof
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | .ok none => pure ()
  saved.restore (restoreInfo := false)
  return none

-- Both searches share a slice of the existing focused allowance.
private def refuteStagedFocus (request : Premise.Request) (target h : Expr)
    (plan : UnfoldingPlan.Plan) (fixedLevels : List Name) (clock : SearchClock)
    (models : ModelVerdicts) (report : FailureReport.Recorder) : TacticM (Option Expr) := do
  let baseRoute := "focused base route"
  let selected ← IO.mkRef #[]
  let lemmas ← IO.mkRef #[]
  let saved ← saveState
  let staged ← observing do
    -- Even this reduced route may reify many selected facts.
    -- The checkpoint still reserves headroom for the caller's rich export.
    let some (base, output, inhabitants) ← exportCheckpoint 12000 do
        exportStage baseRoute <|
          exportGoal request h plan (lemmasOut? := some lemmas) (profile := .base)
            (route := baseRoute) (selectedOut? := some selected)
      | return none
    if vampire.directProof.get (← getOptions) then
      if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
        trace[vampire.routes] "{baseRoute} closed the goal in Lean"
        return some (mkApp h direct)
    let executable ← FailureReport.stage (some report) baseRoute .process vampireExecutable
    let baseState ← saveState
    -- Reserve time for refinement if the first input fails. If it succeeds
    -- at mixed universes, spend the same reserve on its required ground
    -- proof before considering a different input. Both share the 400 ms cap.
    let model ← IO.mkRef none
    let baseProof ← observing <| refuteRendering executable base.problem output inhabitants fixedLevels
      baseRoute clock models report (initialSearchCap? := some 200) (modelOut? := some model)
    match baseProof with
    | .ok proof => return some proof
    | .error error =>
      if error.isInterrupt || error.isRuntime then throw error
      baseState.restore (restoreInfo := false)
    let config : ReifyConfig := { opaqueSets := !vampire.irSetsAsPredicates.get (← getOptions) }
    refuteTargetedFocus base output inhabitants (← selected.get) config fixedLevels executable clock models report
      (← model.get)
  match staged with
  | .ok (some proof) => return some proof
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | .ok none => pure ()
  saved.restore (restoreInfo := false)
  return none

private def enrichmentConfig (options : Options) (focused := false) : ReifyConfig :=
  let instances := vampire.irInstances.get options
  let specialize := vampire.irInstanceMode.get options == "monomorphize" ||
    (focused && vampire.irInstanceMode.get options == "specialize")
  { specializeInstances := instances && specialize
    opaqueSets := !vampire.irSetsAsPredicates.get options
    erasedInstances := instances && !specialize && vampire.irEraseInstanceSorts.get options }

/-- Extend the checked signature in place, keeping every original fact and
the negated goal. Only successfully translated Lean proofs can be added. -/
private def feedbackAttempts (base : Translation) (output : Output)
    (weights : Std.HashMap Name Nat) (fixedLevels : List Name) :
    TacticM (Array (Problem × Output)) := do
  let options ← getOptions
  let extras ← ClauseFeedback.select base.problem weights (← Term.getDeclName?)
    (vampire.feedbackLemmas.get options)
  if extras.isEmpty then return #[]
  let config := enrichmentConfig options
  let observations := base.problem.facts.map fun f =>
    ({ name := f.name, statement := f.statement, proof? := f.proof?, role := f.role } : Source)
  let sources ← extras.mapM fun lemma => do
    let source := Source.ofLemma lemma
    if config.specializeInstances then
      let found ← Instances.specializeAgainst source observations fixedLevels (limit := 1)
      if let some instance_ := found[0]? then return instance_
    return source
  let enriched ← base.enrich sources config fixedLevels
  logTranslation "clause feedback" "enriched" (base.problem.facts.size + sources.size) enriched
  let facts := enriched.problem.facts
  let added := facts.extract base.problem.facts.size facts.size
  if added.isEmpty then return #[]
  let (problem, rendering) ← renderProblem enriched.problem
  if rendering.text == output.text then return #[]
  trace[vampire.routes] "clause feedback added {added.map (·.name)}"
  renderingAttempts problem rendering #[]

private inductive FeedbackResult where
  | proved (proof : Expr)
  | retry (attempts : Array (Problem × Output))
  | skip

private def prepareProbe (options : Options) (clock : SearchClock) : TacticM (Option ClauseProbe) := do
  if !vampire.clauseFeedback.get options || vampire.onlyFacts.get options ||
      vampire.feedbackLemmas.get options == 0 then return none
  let requested := vampire.feedbackSeconds.get options * 1000
  let cap := min requested (((← clock.available).map (· / 2)).getD requested)
  if cap < SearchClock.minSearchMs then return none
  let configured := vampire.executable.get options
  let executable ← if configured.isEmpty then do
      let some path ← defaultFeedbackExecutable?
        | throwError "vampire: clause feedback needs `lake build vampireFeedback` or a patched `vampire.executable`"
      pure path
    else pure configured
  return some { executable, cap, state := ← IO.mkRef .pending }

/-- Reuse the failed focused search when one ran. Otherwise probe the wide
export once, leaving at least half the finite clock for ordinary search. -/
private def probeClauses (probe : ClauseProbe) (base : Translation) (output : Output)
    (inhabitants : Array Expr) (fixedLevels : List Name) (clock : SearchClock)
    (models : ModelVerdicts) (report : FailureReport.Recorder) : TacticM FeedbackResult := do
  let saved ← saveState
  if let .pending ← probe.state.get then
    let cap := min probe.cap (((← clock.available).map (· / 2)).getD probe.cap)
    if cap < SearchClock.minSearchMs then return .skip
    let result ← observing <| clock.slice cap fun slice =>
      refuteRendering probe.executable base.problem output inhabitants fixedLevels "clause feedback"
        slice models report (probe? := some probe)
    match result with
    | .ok proof => return .proved proof
    | .error error =>
      if error.isInterrupt || error.isRuntime then throw error
      saved.restore (restoreInfo := false)
  let .failed status evidence? ← probe.state.get | return .skip
  let some (count, weights) := evidence? | do
    if !(vampire.executable.get (← getOptions)).isEmpty && FailureReport.isModelVerdict status then
      logWarning m!"vampire: {probe.executable} returned {status} without a feedback block. \
        Use the instrumented build from `lake build vampireFeedback` for clause feedback."
    else
      trace[vampire.routes] "clause feedback: {status}, no feedback block from {probe.executable}"
    return .skip
  trace[vampire.routes] "clause feedback: {status}, {count} clauses"
  if weights.isEmpty || !(← clock.canSearch) then return .skip
  let augmented ← observing <| exportCheckpoint 20000 <| exportStage "clause feedback" <|
    feedbackAttempts base output weights fixedLevels
  match augmented with
  | .ok (some attempts) => if !attempts.isEmpty then return .retry attempts
  | .ok none => pure ()
  | .error error =>
    if error.isInterrupt || error.isRuntime then throw error
    trace[vampire.routes] "clause feedback export failed: {error.toMessageData}"
  saved.restore (restoreInfo := false)
  return .skip

private inductive FocusedRetry where
  | specialize (ground : IO.Ref (Option FocusedGroundRetry)) (lastSize : IO.Ref (Option Nat))
  | plan (previousSize : Nat)
  | model (previousSize : Nat)
  | compact (previousSize : Nat)

/-- A TH1 timeout or a TF1 model can hide a small first-order problem. Specialize at the instances in the focused premises, then encode
any remaining higher-order applications. Keep the wide export independent. -/
private def refuteSpecializedFocus (request : Premise.Request) (h : Expr)
    (plan : UnfoldingPlan.Plan) (fixedLevels : List Name) (executable : String)
    (clock : SearchClock) (models : ModelVerdicts) (report : FailureReport.Recorder)
    (retry : FocusedRetry) : TacticM Expr := do
  let mode := if retry matches .compact .. then "specialize" else "monomorphize"
  let options := (← getOptions).set `vampire.irInstanceMode mode
  let (route, options, allowance) := match retry with
    | .specialize .. => ("focused specialized route", options, 6000)
    | .compact _ => ("focused compact route", options, 20000)
    | .model _ => ("focused model specialization", options,
        min 3000 (vampire.irStagedExportHeartbeats.get options))
    | .plan _ => ("unfolding plan route", options.set `vampire.unfoldMode "plan",
        min 6000 (2 * vampire.irStagedExportHeartbeats.get options))
  withOptions (fun _ => options) do
    let some (problem, output, inhabitants) ← exportCheckpoint allowance do
        exportStage route do
          let (translation, rendering, inhabitants) ← exportGoal request h plan
            (profile := .focused) (report? := some report) (route := route)
          let (problem, output) ← if rendering.dialect.higherOrder then do
              let some encoded ← encodedAttempt? translation.problem rendering
                | throwError "vampire: no first-order encoding for the specialized problem"
              pure encoded
            else pure (translation.problem, rendering)
          return (problem, output, inhabitants)
      | throwError "vampire: focused specialization reached its export checkpoint"
    let groundRetry? ← match retry with
      | .specialize ground lastSize => do
        lastSize.set (some output.text.utf8ByteSize)
        pure (some ground)
      | .plan previousSize | .model previousSize | .compact previousSize => do
        unless output.text.utf8ByteSize < previousSize do
          throwError "vampire: retry did not reduce the previous first-order input"
        pure none
    refuteRendering executable problem output inhabitants fixedLevels route clock models report
      (groundRetry? := groundRetry?)
      (initialSearchCap? := match retry with | .model _ => some 300 | _ => none)

private def canFocus (options : Options) (clock : SearchClock) (reserve : Nat := 0) : BaseIO Bool := do
  return vampire.focusedSearch.get options && (← clock.available).all (· > 1000 + reserve)

/-- Refute the (prepared) main goal: export, search, decode, validate and
replay, then close it by `Classical.byContradiction`. Every search draws
from `clock`. The focused route gets at most one second. A full ground
query that timed out after a focused refutation may retry once with part
of the remaining allowance. Otherwise a focused timeout can trigger a
smaller rendering under the shared unfolding plan before wide search. -/
private def refuteMainGoal (request : Premise.Request) (plan : UnfoldingPlan.Plan)
    (missing : IO.Ref (Array Expr)) (clock : SearchClock) (report : FailureReport.Recorder)
    (lostOn? : Option (IO.Ref (Option Bool)) := none)
    (retryAlternative? : Option Bool := none) : TacticM Unit := do
  let goal ← getMainGoal
  let fixedLevels ← Term.getLevelNames
  let (target, proof) ← withNegatedGoal (report? := some report) fun target h => do
    let options ← getOptions
    let models : ModelVerdicts ← IO.mkRef {}
    let probe? ← if retryAlternative?.isNone then prepareProbe options clock else pure none
    -- With at most a second left, the wide route keeps all of it. A retry
    -- under `Nonempty` assumptions skips it: the lost refutation came from
    -- a wide path (`retryAlternative?`).
    if (← canFocus options clock) && retryAlternative?.isNone then
      let saved ← saveState
      let groundRetry ← IO.mkRef none
      let focusedCap := min 1000 ((probe?.map (·.cap)).getD 1000)
      -- Re-collecting a tactic term can execute user code a second time.
      let specialize := probe?.isNone && vampire.irFocusedSpecialization.get options &&
        vampire.irInstances.get options && vampire.irAlternativeAttempt.get options &&
        vampire.irEncoding.get options && vampire.irInstanceMode.get options == "equations" &&
        request.terms.all (·.raw.isIdent)
      let planRetry := specialize && vampire.irPlanRetry.get options &&
        vampire.irStagedExport.get options && vampire.irStagedExportHeartbeats.get options > 0 &&
        vampire.irAlignDefinitions.get options && vampire.unfoldingPlan.get options &&
        !options.contains `vampire.unfoldMode && request.unfold.isEmpty && request.defeq.isEmpty
      let lastSize ← IO.mkRef none
      let focused ← observing <| clock.slice focusedCap fun focusedClock => do
        let lemmas ← IO.mkRef #[]
        let selected ← IO.mkRef #[]
        let allowance := vampire.irStagedExportHeartbeats.get options
        let staged := vampire.irStagedExport.get options && allowance > 0 &&
          (vampire.irInstances.get options || vampire.irAlignDefinitions.get options)
        let exportFocused (report : FailureReport.Recorder) (capture : Bool) :=
          exportStage "focused route" <|
            exportGoal request h plan (lemmasOut? := some lemmas) (profile := .focused)
              (report? := some report) (route := "focused route")
              (selectedOut? := if capture then some selected else none)
        let model ← IO.mkRef none
        let searchFocused (translation : Translation) (output : Output) (inhabitants : Array Expr)
            (reserve : Bool) := do
          if vampire.directProof.get options then
            if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
              trace[vampire.routes] "focused route closed the goal in Lean"
              return mkApp h direct
          let executable ← FailureReport.stage (some report) "focused route" .process vampireExecutable
          -- Cap only the initial query. Grounding a successful refutation
          -- can use the rest of the focused allowance.
          let timeout ← IO.mkRef none
          try
            refuteRendering executable translation.problem output inhabitants fixedLevels "focused route"
              focusedClock models report (groundRetry? := some groundRetry) (probe? := probe?)
              (initialSearchCap? := if reserve then some 500 else none)
              (timeout? := some timeout) (modelOut? := some model)
          finally
            lastSize.set ((← timeout.get).map fun _ => output.text.utf8ByteSize)
        if staged then
          let beforeProbe ← saveState
          let input? ← FailureReport.withScope report fun probeReport =>
            exportCheckpoint allowance (exportFocused probeReport true)
          if let some (translation, output, inhabitants) := input? then
            -- Reserve part of the focused second only for a cheap TH1 export.
            let reserve := specialize && output.dialect == .th1
            let checkpointState ← saveState
            let probed ← observing (searchFocused translation output inhabitants reserve)
            match probed with
            | .ok proof => return proof
            | .error error =>
              if error.isInterrupt || error.isRuntime then throw error
              unless ← focusedClock.canSearch do throw error
              if reserve && (← lastSize.get).isSome then
                beforeProbe.restore (restoreInfo := false)
                let executable ← FailureReport.stage (some report) "focused specialized route" .process vampireExecutable
                return ← refuteSpecializedFocus request h plan fixedLevels executable focusedClock
                  models report (.specialize groundRetry lastSize)
              checkpointState.restore (restoreInfo := false)
              if let some stdout ← model.get then
                let config := enrichmentConfig options (focused := true)
                let executable ← FailureReport.stage (some report) "focused targeted route" .process vampireExecutable
                let selectedSources ← selected.get
                -- As on the reduced route, cap the initial query, leaving
                -- time for the ground proof required by mixed universes.
                if let some proof ← refuteTargetedFocus translation output inhabitants selectedSources
                    config fixedLevels executable focusedClock models report (some stdout)
                    (initialSearchCap? := some 200) then
                  return proof
                -- A model of the polymorphic instance equations can keep
                -- two concrete operations disconnected. Try the specialized
                -- input inside the same focused second, after refinement.
                if specialize && output.dialect == .tf1 && (← focusedClock.canSearch) then
                  beforeProbe.restore (restoreInfo := false)
                  let specialized ← observing <| refuteSpecializedFocus request h plan fixedLevels
                    executable focusedClock models report (.model output.text.utf8ByteSize)
                  match specialized with
                  | .ok proof => return proof
                  | .error e => if e.isInterrupt || e.isRuntime then throw e
              -- Some nested optional passes inherit the checkpoint. Retry
              -- the rich export without it if there is still search time.
              unless ← focusedClock.canSearch do throw error
          else
            trace[vampire.routes] "focused export reached its checkpoint; trying the staged export"
            if let some proof ← focusedClock.slice 400 (fun clock =>
                refuteStagedFocus request target h plan fixedLevels clock models report) then
              return proof
          beforeProbe.restore (restoreInfo := false)
        let (translation, output, inhabitants) ← exportFocused report false
        -- A rich export retried after the checkpoint can still leave
        -- instance paths disconnected. Use the remaining focused time
        -- only for a smaller rendering of the directly matched instances.
        unless staged && specialize && output.dialect == .tf1 do
          return ← searchFocused translation output inhabitants false
        model.set none
        match ← observing (searchFocused translation output inhabitants false) with
        | .ok proof => return proof
        | .error error =>
          if error.isInterrupt || error.isRuntime then throw error
          let offline := report.certificates matches .replay ..
          unless ((← model.get).isSome || offline) && (← focusedClock.canSearch) do throw error
          saved.restore (restoreInfo := false)
          let executable ← FailureReport.stage (some report) "focused compact route" .process vampireExecutable
          refuteSpecializedFocus request h plan fixedLevels executable focusedClock models report
            (.compact output.text.utf8ByteSize)
      match focused with
      | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        saved.restore (restoreInfo := false)
      if let some retry ← groundRetry.get then
        if let some cap ← clock.focusedGroundRetryCap retry.timedOutMs then
          let retried ← observing do
            retry.saved.restore
            trace[vampire.routes] "focused ground search timed out at {retry.timedOutMs} ms, \
              retrying the same input with {cap} ms"
            liftMetaM <| clock.slice cap retry.run
          match retried with
          | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
          | .error error =>
            if error.isInterrupt || error.isRuntime then throw error
            saved.restore (restoreInfo := false)
      else if let some size ← lastSize.get then
        -- A shared unfolding plan can eliminate higher-order applications
        -- that specialization alone leaves behind. Preserve the wide route
        -- on short budgets and charge only the time actually searched.
        if planRetry && (← clock.available).all (· >= 2000) then
          let retried ← observing <| clock.slice 500 fun slice => do
            let executable ← FailureReport.stage (some report) "unfolding plan route" .process vampireExecutable
            refuteSpecializedFocus request h plan fixedLevels executable slice models report (.plan size)
          match retried with
          | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
          | .error error =>
            if error.isInterrupt || error.isRuntime then throw error
            saved.restore (restoreInfo := false)
    let lemmas ← IO.mkRef #[]
    let variants ← IO.mkRef #[]
    -- The wide and equations routes share the goal's preparation.
    let cache ← GoalCache.new
    let (translation, output, inhabitants) ← exportStage "wide route" <|
      exportGoal request h plan lemmas variants (cache? := some cache) (report? := some report)
    -- Easy goals are closed from the selected facts without Vampire.
    if vampire.directProof.get (← getOptions) then
      if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
        trace[vampire] "vampire: proved without translation"
        return (target, ← mkLambdaFVars #[h] (mkApp h direct))
    -- The native rendering, then the first-order encoding of a higher-order
    -- problem. The first proof that replays is used; if none does, the
    -- native rendering's failure is reported.
    let mut attempts ← renderingAttempts translation.problem output (← variants.get)
    if let some probe := probe? then
      match ← probeClauses probe translation output inhabitants fixedLevels clock models report with
      | .proved proof => return (target, ← mkLambdaFVars #[h] proof)
      | .retry enriched => attempts := enriched ++ attempts
      | .skip => pure ()
    -- The sorts without inhabitation evidence, over every rendering: the
    -- proof that fails may come from any of them, with sorts of its own.
    -- The alternative instance mode (`vampire.irAlternativeAttempt`): the same
    -- goal exported in the other `vampire.irInstanceMode`, by default ground
    -- instances (`monomorphize`) behind the polymorphic `equations` export.
    -- It races the others in parallel mode; otherwise it is exported and
    -- searched only once they have failed, with their unspent time and the
    -- reserve computed by `SearchClock.alternativeReserve`.
    let options ← getOptions
    let alternativeMode :=
      if vampire.irInstanceMode.get options == "equations" then "monomorphize" else "equations"
    -- Only a fact polymorphic over a class instance exports differently.
    -- A selected attribute lemma is a ground instance when monomorphizing,
    -- but in the equations mode it is exported as its polymorphic theorem.
    let classPolymorphic (type : Expr) : MetaM Bool :=
      forallTelescopeReducing type fun xs _ => xs.anyM fun x => do
        return (← isClass? (← inferType x)).isSome
    let instancePolymorphic ← (← lemmas.get).anyM fun lemma => do
      if ← classPolymorphic lemma.type then return true
      let .leaf label := lemma.deriv | return false
      unless label.startsWith AttributeLemmas.labelPrefix do return false
      let some name := lemma.proof.getAppFn.constName? | return false
      let some info := (← getEnv).find? name | return false
      classPolymorphic info.type
    let alternativePath := vampire.irInstances.get options && instancePolymorphic &&
      vampire.irAlternativeAttempt.get options
    let racing := vampire.parallel.get options &&
      Export.Internal.Processors.budget options > 1
    -- If the goal already uses set membership, keep its first-order predicate
    -- in the monomorphic retry. For sets used indirectly, a sequential
    -- fixed-premise retry can expose function application. Respect an
    -- explicit choice of encoding. Collection normalizes sets, so do not
    -- reuse the opaque collection or re-elaborate arbitrary tactic terms.
    let predicateSets := alternativePath && !racing && alternativeMode == "monomorphize" &&
      vampire.onlyFacts.get options && !options.contains `vampire.irSetsAsPredicates &&
      (target.find? fun e => e.isAppOf ``Membership.mem &&
        e.getAppArgs[1]?.any (·.isAppOf `Set)).isNone &&
      request.terms.all (·.raw.isIdent) &&
      (← lemmas.get).any (fun lemma => (lemma.type.find? (·.isConstOf `Set)).isSome)
    let alternativeAttempt : TacticM (Option (Array (Problem × Output))) := do
      let saved ← saveState
      try
        let alternativeVariants ← IO.mkRef #[]
        let alternativeOptions := options.set `vampire.irInstanceMode alternativeMode
        let alternativeOptions := if predicateSets then
            alternativeOptions.setBool `vampire.irSetsAsPredicates true
          else alternativeOptions
        let (alternative, rendering, _) ← exportStage s!"{alternativeMode} route" <|
          withOptions (fun _ => alternativeOptions) <|
            exportGoal request h plan (variantsOut? := some alternativeVariants)
              (cache? := if predicateSets then none else some cache)
              (report? := some report) (route := s!"{alternativeMode} route")
        if rendering.text == output.text then return none
        -- Every rendering of the alternative export, as for the default one.
        return some (← renderingAttempts alternative.problem rendering (← alternativeVariants.get))
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        saved.restore (restoreInfo := false)
        cache.clear
        trace[vampire.routes] "{alternativeMode} route: no export: {error.toMessageData}"
        return none
    if alternativePath && racing then
      if let some alternative ← alternativeAttempt then attempts := attempts ++ alternative
    let mut missingTypes := #[]
    for (problem, rendering) in attempts do
      for type in ← Replay.assumptionCandidates problem rendering inhabitants do
        unless ← missingTypes.anyM (isDefEq · type) do missingTypes := missingTypes.push type
    missing.set missingTypes
    -- In sequential mode, hold back part of a finite clock for the
    -- alternative path in case the other renderings time out.
    -- A refutation lost for want of inhabitants (its Skolemization could
    -- not prenex an existential over a sort without evidence) is retried
    -- under `Nonempty` assumptions (`refuteWithAssumptions`), first on the
    -- path that found it.
    let noteLost (onAlternative : Bool) : TacticM Unit := do
      if let some lostOn := lostOn? then
        if (← lostOn.get).isNone then lostOn.set (some onAlternative)
    let sequentialAlternative := alternativePath && !racing
    -- The retry of a refutation the alternative path lost starts there.
    let alternativeFirst ← if sequentialAlternative && retryAlternative? == some true then
        alternativeAttempt
      else pure none
    if let some alternative := alternativeFirst then
      trace[vampire.routes] "retrying the {alternativeMode} route first"
      match ← observing (refuteAttempts alternative inhabitants fixedLevels clock models report s!"{alternativeMode} route") with
      | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        unless ← clock.canSearch do throw error
    let available := (← clock.available).getD 0
    let reserve := if sequentialAlternative && clock.finite && alternativeFirst.isNone &&
        retryAlternative? != some false then
        SearchClock.alternativeReserve options available
      else 0
    let attemptsResult ← observing <|
      if reserve > 0 then
        clock.slice (available - reserve) fun clock => refuteAttempts attempts inhabitants fixedLevels clock models report
      else refuteAttempts attempts inhabitants fixedLevels clock models report
    let falseProof ← match attemptsResult with
      | .ok proof => pure proof
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        if ← lostForInhabitants error then noteLost false; throw error
        if !sequentialAlternative || alternativeFirst.isSome then throw error
        unless ← clock.canSearch do throw error
        let some alternative ← alternativeAttempt | throw error
        trace[vampire.routes] "trying the {alternativeMode} route after: {error.toMessageData}"
        match ← observing (refuteAttempts alternative inhabitants fixedLevels clock models report s!"{alternativeMode} route") with
        | .ok proof => pure proof
        | .error alternativeError =>
          if alternativeError.isInterrupt || alternativeError.isRuntime then throw alternativeError
          if ← lostForInhabitants alternativeError then noteLost true
          throw error
    return (target, ← mkLambdaFVars #[h] falseProof)
  FailureReport.stage (some report) "goal closure" .proofCheck do
    let proof := mkApp2 (mkConst ``Classical.byContradiction) target proof
    let proof ← instantiateMVars proof
    if proof.hasSorry then
      throwError "vampire: the reconstructed proof contains `sorry`"
    unless ← isDefEq (← inferType proof) target do
      throwError "vampire: the reconstructed proof does not prove the goal"
    goal.assign proof
    replaceMainGoal []

private def decompositionBranches? (goal : MVarId) (limit : Nat) : TacticM (Option (Array MVarId)) := do
  if let some branches ← GoalDecomposition.split? goal limit then return some branches
  GoalDecomposition.extensionality? goal limit (← Term.getDeclName?)

/-- Only facts usable in the original goal's context. A field may need
instances of the user's hints at its newly introduced variables. -/
private def selectedDirectFacts (request : Premise.Request) (specialize := false)
    (originalStatements := false) :
    TacticM (Array Lemma) :=
  withNegatedGoal fun target h => do
    let opaqueSets := !vampire.irSetsAsPredicates.get (← getOptions)
    let collection ← withOptions (·.setBool `vampire.opaqueSets opaqueSets)
      (Premise.collect request h.fvarId! (originalStatements := originalStatements))
    let specialized ← if specialize then
        Export.BridgeLemmas.collect collection.premises target none false
      else pure #[]
    let base := baseFacts { collection with premises := specialized ++ collection.premises }
    return base.lemmas.filter (!·.proof.containsFVar h.fvarId!)

private def closeDirect (facts : Array Lemma) (goal : MVarId) (tryRules := false) : TacticM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let mut result ← Export.Internal.proveWithoutTranslation? target facts
  if tryRules && result.isNone then
    result ← Export.Internal.proveBySelectedRules? target facts
    if result.isNone then result ← Export.BridgeLemmas.proveByReversedOrder? target facts
  let some proof := result | return false
  if proof.hasMVar || proof.hasSorry || !(← isDefEq (← inferType proof) target) then return false
  goal.assign proof
  return true

/-- Make the definition plan once, before the prover adds generated facts.
Only selected identifiers and the goal's own hypotheses enter this pass. -/
private def trySelectedPlan (request : Premise.Request) (plan : UnfoldingPlan.Plan) : TacticM Bool := do
  let options ← getOptions
  let allowance := vampire.directProofHeartbeats.get options
  unless vampire.onlyFacts.get options && vampire.directProof.get options && allowance > 0 &&
      vampire.unfoldingPlan.get options && !request.terms.isEmpty && request.terms.size ≤ 12 &&
      request.terms.all (·.raw.isIdent) do return false
  let saved ← saveState
  let tried ← observing <| exportCheckpoint allowance do
    let facts ← selectedDirectFacts request
    let goal ← getMainGoal
    goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      let some proof ← Export.Internal.proveBySelectedPlan? target facts plan | return false
      goal.assign proof
      return true
  match tried with
  | .ok (some true) =>
    trace[vampire.routes] "closed the goal with a shared unfolding plan for the selected facts"
    replaceMainGoal []
    return true
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | _ => pure ()
  saved.restore (restoreInfo := false)
  return false

/-- On one core a whole-record search can consume the wall budget before
its fields are ever considered. With the supplied premises, try the
constructor's proof fields using the given facts and the binders introduced
for each field. No ATP search or premise discovery happens here. -/
private def trySelectedFields (request : Premise.Request) (plan : UnfoldingPlan.Plan)
    (limit : Nat) : TacticM Bool := do
  let options ← getOptions
  let allowance := vampire.directProofHeartbeats.get options
  unless vampire.directProof.get options && allowance > 0 && request.terms.all (·.raw.isIdent) do
    return false
  let saved ← saveState
  let tried ← observing <| exportCheckpoint allowance do
    let remaining := (← getGoals).drop 1
    let some branches ← GoalDecomposition.split? (← getMainGoal) limit | return false
    for branch in branches do
      let (introduced, goal, _) ← GoalPreparation.introduceFirstOrderGoal branch plan
      setGoals [goal]
      let selected := { request with goalBinders := request.goalBinders ++ introduced }
      let facts ← selectedDirectFacts selected (specialize := true)
      unless ← closeDirect facts goal do
        if (← GoalDecomposition.simplify goal facts).isSome then return false
    setGoals remaining
    return true
  match tried with
  | .ok (some true) =>
    trace[vampire.routes] "selected facts closed all constructor fields"
    return true
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | _ => pure ()
  saved.restore
  return false

/-- Try the requested facts on the current goal. This can avoid function
extensionality on a matching equality or initialization of the rewrite
index before a race. One checkpoint bounds collection and all branches
together. Leave arbitrary hint elaborators to the normal route so that a
failed probe cannot run them twice. -/
private def tryDirectBeforeIndex (request : Premise.Request) (splitLimit : Nat)
    (originalStatements := false) : TacticM Bool := do
  let options ← getOptions
  let allowance := vampire.directProofHeartbeats.get options
  unless vampire.directProof.get options && allowance > 0 && request.terms.all (·.raw.isIdent) do
    return false
  let saved ← saveState
  let attempt ← observing <| exportCheckpoint allowance do
    let facts ← selectedDirectFacts request (originalStatements := originalStatements)
    let goal ← getMainGoal
    unless ← closeDirect facts goal (tryRules := originalStatements) do
      if splitLimit == 0 then return false
      let some branches ← decompositionBranches? goal splitLimit | return false
      unless ← branches.allM (fun branch => closeDirect facts branch) do return false
    replaceMainGoal []
    return true
  match attempt with
  | .ok (some true) =>
    trace[vampire.routes] "selected facts closed the goal before premise indexing"
    return true
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | _ => pure ()
  saved.restore
  return false

private def selectedProofRoots (request : Premise.Request) : TacticM (Array Expr) := do
  unless vampire.onlyFacts.get (← getOptions) do return #[]
  withMainContext do
    let lctx ← getLCtx
    let mut roots := (request.goalBinders.filter lctx.contains).map mkFVar
    if request.localHypotheses then
      for decl in lctx do
        unless decl.isImplementationDetail do roots := roots.push decl.toExpr
    for term in request.terms do
      try
        let (proof, type, _) ← Premise.elabHint term
        roots := roots.push proof |>.push type
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
    return roots

mutual

/-- Refute the prepared main goal. If that fails while some sorts have no
inhabitation evidence, assume `Nonempty τ` for them (up to four), refute
again, and prove the cases where a used assumption fails separately
(`EmptyDomains`). -/
private partial def refuteWithAssumptions (request : Premise.Request) (plan : UnfoldingPlan.Plan)
    (depth : Nat) (clock : SearchClock) (report : FailureReport.Recorder)
    (leaveGoals := false) : TacticM Unit := do
  let missing ← IO.mkRef #[]
  let lostOn ← IO.mkRef none
  let saved ← saveState
  try
    refuteMainGoal request plan missing clock report (lostOn? := some lostOn)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    let types := (← missing.get).extract 0 4
    unless vampire.deferInhabitants.get (← getOptions) && !types.isEmpty && depth < 4 do throw error
    saved.restore
    let goal ← getMainGoal
    let preserve ← selectedProofRoots request
    trace[vampire] "vampire: assuming nonempty {types}"
    let mut chain := #[]
    let mut current := goal
    for type in types do
      let (inner, assumed) ← EmptyDomains.assume current type
      chain := chain.push (current, type, assumed)
      current := inner
    -- If the fallback fails too, report the original failure.
    try
      setGoals [current]
      refuteMainGoal request plan (← IO.mkRef #[]) clock report
        (retryAlternative? := ← lostOn.get)
      let mut remaining := #[]
      for (outer, type, assumed) in chain.reverse do
        let before? ← if leaveGoals then some <$> saveState else pure none
        if let some empty ← EmptyDomains.discharge outer type assumed (preserve := preserve) then
          trace[vampire] "vampire: proving the case where {type} is empty"
          setGoals [empty]
          let prove (child : FailureReport.Recorder) :=
            proveMainGoal { request with lenient := true } plan.opened (depth + 1) clock child
          if let some before := before? then
            -- Automatic discharge clears unselected hypotheses and may
            -- simplify away the emptiness hypothesis. If it fails, expose
            -- the actual case split with the user's full local context.
            let openCase? ← FailureReport.withScope report fun child => do
              try
                prove child
                return none
              catch failure =>
                if failure.isInterrupt || failure.isRuntime then throw failure
                unless ← FailureReport.canLeaveOpen child do throw failure
                before.restore
                let branch ← EmptyDomains.splitWithProof outer type (← instantiateMVars assumed) `hEmpty
                return some branch.mvarId
            if let some branch := openCase? then remaining := remaining.push branch
          else
            prove report
      setGoals remaining.reverse.toList
    catch fallback =>
      if fallback.isInterrupt || fallback.isRuntime then throw fallback
      trace[vampire] "vampire: the refutation with assumed inhabitants failed: {fallback.toMessageData}"
      throw error

/-- Split the main goal with its constructors or an `@[ext]` lemma
(`GoalDecomposition`), at most `limit` branches, and prove each branch with
`proveMainGoal`. The branches share `clock` equally among those still to
prove. In partial mode, keep unsolved branches in constructor order. -/
private partial def proveDecomposed (request : Premise.Request) (plan : UnfoldingPlan.Plan)
    (depth limit : Nat) (clock : SearchClock) (report : FailureReport.Recorder)
    (leaveGoals := false) : TacticM Bool := do
  let some branches ← decompositionBranches? (← getMainGoal) limit | return false
  trace[vampire] "vampire: decomposed the goal into {branches.size} branch(es)"
  if let some left ← clock.available then
    trace[vampire.routes] "goal decomposition: {branches.size} branch(es) share {left} ms"
  let mut remaining := #[]
  for h : i in [:branches.size] do
    setGoals [branches[i]]
    let prove (clock : SearchClock) :=
      proveMainGoal { request with lenient := true } plan.opened (depth + 1) clock report leaveGoals
    match ← clock.available with
    | none => prove clock
    | some left => clock.slice (left / (branches.size - i)) prove
    if leaveGoals then remaining := remaining ++ (← getUnsolvedGoals).toArray
  setGoals remaining.toList
  return true

/-- Race the main attempt (`refuteWithAssumptions`) against the decomposition
(`proveDecomposed`) of the same prepared goal, each in its own tactic state.
The first proof wins and cancels the other worker with its prover processes.
The decomposition gets its processors first (`vampire.decompositionProcessors`
percent, rounded up, of `processors`); the main attempt the rest, at least
one. Each may use the whole clock, which is charged the longer of the two. -/
private partial def raceDecomposition (request : Premise.Request) (plan : UnfoldingPlan.Plan)
    (depth limit : Nat) (clock : SearchClock) (processors : Nat)
    (report : FailureReport.Recorder) : TacticM Unit := do
  let share := min 100 (vampire.decompositionProcessors.get (← getOptions))
  let splitProcessors := max 1 (min (processors - 1) ((processors * share + 99) / 100))
  let mainProcessors := max 1 (processors - splitProcessors)
  trace[vampire.routes] "racing goal decomposition ({splitProcessors} processors) \
    against the main attempt ({mainProcessors})"
  let forks ← clock.fork 2
  let main : TacticM Unit :=
    withOptions (Export.Internal.Processors.withBudget · mainProcessors) <|
      refuteWithAssumptions request plan depth forks[0]! report
  let split : TacticM Unit :=
    withOptions (Export.Internal.Processors.withBudget · splitProcessors) do
      unless ← proveDecomposed request plan depth limit forks[1]! report do
        throwError "vampire: goal decomposition did not split the goal"
  let tacticContext ← read
  let tacticState ← get
  let termContext ← readThe Term.Context
  let termState ← getThe Term.State
  let workers := #[split, main].map fun action =>
    ((action tacticContext).run tacticState).run termContext termState
  try
    let ((_, tacticState), termState) ← Export.Internal.raceMeta workers
    set tacticState
    set termState
  finally
    clock.settle forks

/-- Prove the main goal: prepare it and refute it; if that fails, split it with
its constructors or an `@[ext]` lemma (`GoalDecomposition`) and prove each
branch the same way, up to `depth` 2 and `vampire.decompositionGoalLimit`
branches per split. All searches draw from `clock`.

A goal the decomposition can split does not wait for the main attempt to fail:
- With `vampire.parallel` and more than one processor, the decomposition races
  the main attempt from the start and gets its processors first
  (`raceDecomposition`).
- In sequential search with a finite clock, it holds back
  `vampire.decompositionReserve` percent of the clock from the main attempt,
  which could otherwise use it all although the decomposition is often what
  proves such a goal. The decomposition gets the reserve and whatever the main
  attempt left unspent. -/
private partial def proveMainGoal (request : Premise.Request) (inherited : Array Name)
    (depth : Nat) (clock : SearchClock) (parent : FailureReport.Recorder)
    (leaveGoals := false) : TacticM Unit :=
  FailureReport.withScope parent fun report => do
    -- Restore the original statement when no user-facing split succeeds.
    let original? ← if leaveGoals then some <$> saveState else pure none
    let options ← getOptions
    -- Preserve the conclusion a supplied rule can match. For example,
    -- turning a function equality into a pointwise equality first hides
    -- the match against a rule about the whole function. Keep the
    -- original premises too, so both sides use the same notation. Leave
    -- explicit unfolding requests and non-identifier hints to preparation.
    if depth == 0 && vampire.onlyFacts.get options && !request.terms.isEmpty &&
        request.terms.size ≤ 12 && request.unfold.isEmpty && request.defeq.isEmpty then
      if ← tryDirectBeforeIndex request 0 (originalStatements := true) then return
    let (plan, request) ← prepareMainGoal request (root := depth == 0) (report? := some report)
    let plan := { plan with opened := inherited ++ plan.opened.filter (!inherited.contains ·) }
    if depth == 0 && (← trySelectedPlan request plan) then return
    -- Newly introduced arguments can make an original rule applicable.
    if depth == 0 && vampire.onlyFacts.get options && !request.goalBinders.isEmpty &&
        request.terms.size ≤ 12 && request.unfold.isEmpty && request.defeq.isEmpty then
      if ← tryDirectBeforeIndex request 0 (originalStatements := true) then return
    if vampire.irConstructorWitness.get options && (← clock.available).all (· >= 1200) then
      let saved ← saveState
      let rewritten? ← exportCheckpoint 1200 do
        ConstructorWitness.rewrite? (← getMainGoal) request
      if let some (some rewritten) := rewritten? then
        trace[vampire.routes] "trying the goal after selected constructor-witness substitution"
        setGoals [rewritten]
        let cap := min 2000 ((← clock.available).getD 8000 / 4)
        -- The rewritten export and replay must leave Lean work for the
        -- original goal, in addition to preserving its solver allowance.
        let witness ← observing <| FailureReport.withScope report fun witnessReport =>
          exportCheckpoint 12000 <| clock.slice cap fun slice =>
            withOptions (vampire.irConstructorWitness.set · false) <|
              refuteWithAssumptions request plan depth slice witnessReport
        match witness with
        | .ok (some ()) =>
          trace[vampire.routes] "constructor-witness substitution closed the goal"
          return
        | .error error => if error.isInterrupt || error.isRuntime then throw error
        | .ok none => pure ()
      saved.restore (restoreInfo := false)
      if rewritten?.any Option.isSome then
        trace[vampire.routes] "constructor-witness attempt failed; retrying the original goal"
    let limit := min 8 (vampire.decompositionGoalLimit.get options)
    let decomposes := vampire.decomposeGoals.get options && depth < 2 && limit > 0
    let candidate ← if decomposes then
        pure ((← observing? (GoalDecomposition.isCandidate (← getMainGoal))).getD false)
      else pure false
    let processors := Export.Internal.Processors.budget options
    -- A partial result cannot win a race against a complete proof.
    let race := !leaveGoals && candidate && vampire.parallel.get options && processors > 1
    -- For property classes an explicit lemma may already prove the field
    -- under its binders, even when the carrier need not be inhabited.
    -- Keep ordinary conjunctions on the focused route before indexing.
    if candidate && !race then
      let explicitClass := !request.terms.isEmpty &&
        (← getMainTarget).getAppFn.constName?.any (isClass (← getEnv))
      if vampire.onlyFacts.get options || explicitClass then
        if ← trySelectedFields request plan limit then return
    let reserve ← if candidate then
      pure ((← clock.available).getD 0 * min 100 (vampire.decompositionReserve.get options) / 100)
    else pure 0
    let index := AttributeLemmas.usesRewriteIndex options
    if index && (race || !(← canFocus options clock reserve)) then
      if ← tryDirectBeforeIndex request (if candidate then limit else 0) then return
    if race then
      -- Unlike the prover races, these workers may perform wide premise
      -- selection. Warm the rewrite index on this thread before spawning them.
      let ready ← if index then
        FailureReport.stage (some report) "premise index" .premiseSelection AttributeLemmas.ensureRewriteIndex
      else pure true
      if ready then
        return ← raceDecomposition request plan depth limit clock processors report
    let saved ← saveState
    try
      if reserve == 0 then
        refuteWithAssumptions request plan depth clock report leaveGoals
      else
        let main := (← clock.available).getD 0 - reserve
        trace[vampire.routes] "holding back {reserve} ms of {main + reserve} ms for goal decomposition"
        clock.slice main (fun slice => refuteWithAssumptions request plan depth slice report leaveGoals)
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      if let some original := original? then
        unless ← FailureReport.canLeaveOpen report do throw error
        saved.restore
        if decomposes && (← proveDecomposed request plan depth limit clock report true) then return
        -- Discard preparation, introduced binders and speculative assignments.
        original.restore
        return
      unless decomposes do throw error
      saved.restore
      try
        unless ← proveDecomposed request plan depth limit clock report do throw error
      catch fallback =>
        if fallback.isInterrupt || fallback.isRuntime then throw fallback
        trace[vampire] "vampire: the decomposed goal failed: {fallback.toMessageData}"
        throw error

end

/-- Certificate production and consumption use the same sequential route
order. Neither may short-circuit through a cached Lean proof. -/
private def runCertificate (request : Premise.Request) (session : Certificates.Session) :
    TacticM Unit := do
  let options := vampire.parallel.set (Reify.withStableHints (← getOptions)) false
  let options := vampire.cache.set options false
  let options := match session with
    | .replay .. => vampire.executable.set options "<offline replay>"
    | _ => options
  withOptions (fun _ => options) do
    FailureReport.withReport (certificates := session) fun report => do
      let clock ← SearchClock.create options
      proveMainGoal request #[] 0 clock report (vampire.leaveGoals.get options)

private def replayCertificates (request : Premise.Request) (entries : Array Certificates.Entry) :
    TacticM (Array Certificates.Entry) := do
  let used ← IO.mkRef #[]
  try
    runCertificate request (.replay entries used)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    throwError "vampire_replay: could not reconstruct the saved proof. Regenerate with `vampire?`.\n{error.toMessageData}"
  return ← used.get

/-- Close the remaining goals over their contexts before comparing two
runs. Goal preparation introduces fresh locals and assigned metavariables. -/
private def openStatements : TacticM (List Expr) := do
  (← getUnsolvedGoals).mapM fun goal => goal.withContext do
    let locals := (← getLCtx).foldl (init := #[]) fun acc decl =>
      if decl.isImplementationDetail then acc else acc.push decl.toExpr
    instantiateMVars (← mkForallFVars locals (← instantiateMVars (← goal.getType)) (usedLetOnly := false))

elab_rules : tactic
  | `(tactic| vampire_export $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    observePreparedGoal "vampire_export" request fun request h plan report => do
      let variants ← IO.mkRef #[]
      let (translation, output, _) ← exportGoal request h plan (variantsOut? := some variants)
        (report? := some report)
      logInfo m!"{output.dialect}:\n{output.text}"
      if let some (_, encoded) ← encodedAttempt? translation.problem output then
        logInfo m!"{encoded.dialect} (first-order encoding):\n{encoded.text}"
      if let some (_, datatyped) ← datatypeAttempt? translation.problem output then
        logInfo m!"{datatyped.dialect} (datatypes):\n{datatyped.text}"
      for (problem, variant) in ← variants.get do
        logInfo m!"{variant.dialect} (ground variant):\n{variant.text}"
        if let some (_, encoded) ← encodedAttempt? problem variant then
          logInfo m!"{encoded.dialect} (ground variant, first-order encoding):\n{encoded.text}"
  | `(tactic| vampire_status $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    observePreparedGoal "vampire_status" request fun request h plan report => do
      let (translation, output, _) ← exportGoal request h plan (report? := some report)
      let route := s!"vampire_status/{output.dialect}"
      let executable ← FailureReport.stage (some report) route .process vampireExecutable
      let stdout ← runVampire executable output.text (report? := some report) (route := route)
      let status := searchStatus stdout
      logInfo m!"vampire: {output.dialect}, SZS status {status}"
      -- The datatype pass matters only where the plain search fails.
      if refutationStatuses.contains status then return
      if let some (_, datatyped) ← datatypeAttempt? translation.problem output then
        let stdout ← runVampire executable datatyped.text
          (extraArgs := #["--proof", "off"] ++ datatypeArguments datatyped)
          (report? := some report) (route := route ++ "/datatypes")
        logInfo m!"vampire: {datatyped.dialect} with datatypes, SZS status {searchStatus stdout}"
  | `(tactic| vampire_decode $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    observePreparedGoal "vampire_decode" request fun request h plan report => do
      let (translation, output, _) ← exportGoal request h plan (report? := some report)
      let route := s!"vampire_decode/{output.dialect}"
      let executable ← FailureReport.stage (some report) route .process vampireExecutable
      let search (output : Output) (tag := "") := runVampire executable output.text
        (extraArgs := proofArguments output.dialect ++ datatypeArguments output) (tag := tag)
        (report? := some report) (route := route)
      let stdout ← search output
      let status := searchStatus stdout
      unless refutationStatuses.contains status do
        logInfo m!"vampire: {output.dialect}, SZS status {status}, no proof"
        return
      let (problem, _, proof) ← FailureReport.stage (some report) route (.decode status) <|
        decodeSearchProof translation.problem output stdout (some fun output => search output "typed-proof")
      FailureReport.stage (some report) route (.validation status) (proof.validate problem)
      logInfo m!"vampire: {output.dialect}, SZS status {status}, \
        {proof.steps.size} steps, {proof.symbols.size} prover symbols"
  | `(tactic| vampire_replay $[$files:str]* $[$only]? $before* $[$facts]? $after*) =>
    focus <| withCallOptions only.isSome (before ++ after) do
      let request ← requestOf facts (before ++ after) only.isSome
      let entries ← files.mapM fun file => Certificates.load file.getString
      if entries.size > 1 && entries.any (·.query.isNone) then
        throwError "vampire_replay: multiple files require the query headers written by `vampire?`"
      let used ← replayCertificates request entries
      for (file, entry) in files.zip entries do
        unless used.contains entry do
          throwErrorAt file "vampire_replay: certificate did not contribute to this proof"
  | `(tactic| vampire? $[$only]? $before* $[$facts]? $after*) =>
    focus <| withCallOptions only.isSome (before ++ after) do
      let request ← requestOf facts (before ++ after) only.isSome
      let found ← IO.mkRef #[]
      let initial ← saveState
      runCertificate request (.record found)
      let solved ← saveState
      let remaining ← openStatements
      let entries ← found.get
      initial.restore
      -- Verify the suggestion from scratch, discarding unsuccessful routes.
      -- If replay is unavailable the original proof is still useful.
      try
        let used ← replayCertificates request entries
        -- A discarded refutation may have guided a later route. Verify
        -- the smaller set as well before suggesting only those paths.
        if used.size < entries.size then
          initial.restore
          let checked ← replayCertificates request used
          unless checked.size == used.size do
            throwError "the reduced set of certificates changed the proof route"
        unless remaining == (← openStatements) do
          throwError "the remaining goals changed during replay"
        let paths ← used.mapM fun entry => return Syntax.mkStrLit (← Certificates.save entry)
        let suggestion ← `(tactic| vampire_replay $[$paths:str]* $[$only]? $before* $[$facts]? $after*)
        Meta.Tactic.TryThis.addSuggestion (← getRef) suggestion
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        solved.restore
        logWarning m!"vampire? could not produce a verified replay suggestion: {error.toMessageData}"
  | `(tactic| vampire $[$only]? $before* $[$facts]? $after*) => focus <| withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    -- Include name resolution so declarations added in the same scope can
    -- shadow a hint without changing its spelling.
    let text := toString (only.map (·.raw.prettyPrint)) ++ toString (facts.map (·.raw.prettyPrint)) ++
      toString (settings.map (·.raw.prettyPrint))
    let text ← if vampire.cache.get (← getOptions) then do
      let names := request.terms.foldl (fun names term => collectHintNames names term.raw) #[]
      let resolutions ← names.mapM fun name => resolveGlobalName name (enableLog := false)
      pure s!"{text}{repr resolutions}{repr request.unfold}{repr request.defeq}"
    else pure text
    Cache.withCache text <| FailureReport.withReport fun report => do
      -- One search clock for the whole call, after the call's own settings.
      let clock ← SearchClock.create (← getOptions)
      proveMainGoal request #[] 0 clock report (vampire.leaveGoals.get (← getOptions))

end VampireHammer.IR
