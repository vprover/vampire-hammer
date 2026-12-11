import VampireHammer.Lemma
import VampireHammer.IR.Check
import VampireHammer.IR.Reify
import VampireHammer.IR.Instances
import VampireHammer.IR.Structures
import VampireHammer.IR.Datatypes
import VampireHammer.IR.IndexedInversion
import VampireHammer.IR.Fibers
import VampireHammer.IR.GuardedCarriers
import VampireHammer.IR.SubtypeProjection
import VampireHammer.IR.Encoding
import VampireHammer.IR.Cache
import VampireHammer.IR.SearchClock
import VampireHammer.IR.Monomorphize
import VampireHammer.IR.Interpret
import VampireHammer.IR.TPTP
import VampireHammer.IR.Proof.Validate
import VampireHammer.IR.Replay
import VampireHammer.IR.IteAxioms
import VampireHammer.Premise
import VampireHammer.Export.Premises
import VampireHammer.Export.BridgeLemmas
import VampireHammer.Export.Processors
import VampireHammer.Export.Parallel
import VampireHammer.Export.SearchBudget
import VampireHammer.Export.DirectProof
import VampireHammer.Export.DefinitionAlignment
import VampireHammer.Export.CoercionNormalization
import VampireHammer.ProcessRunner
import VampireHammer.GoalPreparation
import VampireHammer.GoalDecomposition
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

private def exportStage (route : String) (action : TacticM α) : TacticM α := do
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
  for c in source.statement.getUsedConstants do
    let some ground := groundLevels[c]? | continue
    let .const _ levels := (source.statement.find? fun
        | .const n _ => n == c
        | _ => false).getD (.sort .zero) | continue
    unless levels.length == ground.length do continue
    for (l, g) in levels.zip ground do
      if let .param p := l then
        if undetermined.contains p && !assigned.contains p then assigned := assigned.insert p g
  let levels := undetermined.map fun p => assigned.getD p Level.one
  return { source with
    statement := source.statement.instantiateLevelParams undetermined levels
    proof? := source.proof?.map (·.instantiateLevelParams undetermined levels) }

/-- Translate facts into one IR problem with a shared signature. A fact that
cannot be reified, or whose interpretation does not round-trip, is reported in
`rejected` and leaves the signature unchanged. If the built-in `ite` breaks the
round trip, the fact is retried with conditionals as atoms. -/
def translateInOrder (sources : Array Source) (config : ReifyConfig := {}) (fixedLevels : List Name := [])
    : MetaM Translation := do
  let mut state : ReifyState := {}
  let mut facts := #[]
  let mut rejected := #[]
  -- Levels of the constants that the facts over the declaration's own
  -- universes use (the goal and its hypotheses).
  let mut groundLevels : Std.HashMap Name (List Level) := {}
  for source in sources do
    unless (collectLevelParams {} source.statement).params.all fixedLevels.contains do continue
    for c in source.statement.getUsedConstants do
      if let some (.const _ levels@(_ :: _)) := source.statement.find? fun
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
        let reify (from_ : ReifyState) :=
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
        if let some e := consistent then
          reasons := reasons.push m!"inconsistent with the other facts: {e}"
        else if ← roundTrips next.sig fact then
          state := next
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
  return { problem, rejected }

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
    (allowLostPortfolioOutput : Bool := false) : CoreM String := do
  let base := vampire.outputPath.get (← getOptions)
  let path? : Option System.FilePath := if base.isEmpty then none
    else if tag.isEmpty then some base
    else
      let file : System.FilePath := base
      some (file.withExtension s!"{tag}.{file.extension.getD "p"}")
  if let some path := path? then
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (text ++ "\n")
  let start ← IO.monoMsNow
  let output ← runProcess {
      cmd := executable
      args := #["--input_syntax", "tptp", "--time_limit",
        if timeLimitMs == 0 then "0" else s!"{max 1 (timeLimitMs / 100)}d"] ++ extraArgs }
    (text ++ "\n") (proverDeadline timeLimitMs)
  VampireHammer.timingLog s!"PROVER {tag} {(← IO.monoMsNow) - start}ms"
  trace[vampire.timing] "Vampire{if tag.isEmpty then "" else s!" ({tag})"}: {(← IO.monoMsNow) - start} ms"
  if let some path := path? then
    IO.FS.writeFile (path.toString ++ ".out") output.stdout
  if output.exitCode != 0 && searchStatus output.stdout == "Unknown" &&
      !(allowLostPortfolioOutput && lostPortfolioOutput output.stdout) then
    let diagnostic := if output.stderr.trimAscii.isEmpty then output.stdout else output.stderr
    let message := diagnostic.trimAscii.toString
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
formula-naming threshold. AVATAR stays on in every dialect: the replay binds
split atoms and checks the SAT trail. A split component over a type variable
is a type quantifier inside a formula, outside the IR's rank-1 fragment; the
decoder keeps such a component out of the IR, and the replay binds the atom to
`∀ ᾱ, component` in Lean (`Proof.Step.avatarComponent?`). -/
def replayArguments (options : Options) (dialect : Dialect) (abstraction : Bool := false)
    (datatypes : Bool := false) : Array String :=
  let extra := (vampire.irOptions.get options).splitOn " " |>.filter (· ≠ "") |>.toArray
  let explicitExt := (Array.range extra.size).reverse.findSome? fun i =>
    if extra[i]! == "--func_ext" || extra[i]! == "-fe" then extra[i + 1]? else none
  let retryExt := abstraction && explicitExt.isNone
  let functionExt := explicitExt <|> if retryExt then some "abstraction" else none
  let naming := toString (vampire.irNaming.get options)
  -- Every dialect uses Vampire's portfolio on the available cores (Vampire
  -- picks a higher-order schedule for THF). Scheduled strategies decode their
  -- own options, so the replay requirements are forced again inside every worker.
  let forced := "proof=tptp_ac:replay=on:skolemization=syntactic:shuffle_input=off:newcnf=off" ++
    ":proof_extra=replay:naming=" ++ naming ++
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
  portfolio ++ proofArguments dialect ++ extensionality ++ induction ++ #["--naming", naming] ++ extra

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
    let field := if key.getId == `timeout then `timeLimit else key.getId
    let name := `vampire ++ field
    let some decl := (← getOptionDecls).find? name
      | throwErrorAt key "unknown setting `{key.getId}`: there is no option `{name}`"
    let value : DataValue ← match decl.defValue, value.raw with
      | .ofBool _, .ident _ _ v _ =>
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

/-- An enriched fact as a translation source. -/
private def sourceOf (lemma : Lemma) : Source :=
  let label := lemma.deriv.toString
  let name := if label.startsWith "❰" then (label.drop 1).dropEnd 1
    else if label.startsWith "lctxLem " then label.drop 8 else label
  { name := Name.mkSimple name.toString, statement := lemma.type, proof? := some lemma.proof
    role := if label == Export.Internal.negatedGoalLabel then .negatedConjecture else .axiom }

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

/-- The premises of a refutation of the main goal, given `negatedGoal : ¬ goal`
in the local context: the base collection, enriched (`enrichFacts`).
Also returns the closed inhabitants that hints supplied. -/
def goalSources (request : Premise.Request) (negatedGoal : FVarId) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none) (focused : Bool := false)
    (cache? : Option GoalCache := none) :
    TacticM (Array Source × Array Expr) := do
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
        let collection ← Premise.collect request negatedGoal
        let .app _ target ← negatedGoal.getType | throwError "expected a negated goal"
        let specialized ← liftMetaM <| Export.BridgeLemmas.collect collection.premises target
          (← Term.getDeclName?) (!onlyFacts)
        if let some cache := cache? then
          if premisesClosed collection specialized then
            cache.premises.set (some (collection, specialized))
        pure (collection, specialized)
    let premises := if focused then collection.premises.filter fun premise =>
        match premise.origin with
        | .hint label => !specialized.any (·.origin == .specialized label false)
        | _ => true
      else collection.premises
    let base := baseFacts { collection with premises := premises ++ specialized }
    let (lemmas, _) ← Export.Internal.enrichFacts base negatedGoal definitions
      (constructorProjections := true) (focused := focused) (parts? := cache?.map (·.parts))
    pure (collection, lemmas)
  if let some out := lemmasOut? then out.set lemmas
  let inhabitants := collection.inhabitants.filterMap fun hint =>
    if hint.type.isForall || !hint.levelParams.isEmpty then none else some hint.value
  return (lemmas.map sourceOf, inhabitants)

private def vampireExecutable : TacticM String := do
  let configured := vampire.executable.get (← getOptions)
  if configured.isEmpty then defaultVampireExecutable else pure configured

/-- Render a problem in the most restrictive dialect. If none can express it
and it contains conditionals, which Vampire's THF lacks, render it again with
conditionals as an axiomatized constant (`Problem.withIteAxioms`). Returns
the problem that was rendered, for decoding and replay. -/
def renderProblem (problem : Problem) (datatypes : Bool := false) : MetaM (Problem × Output) := do
  let withDatatypes (problem : Problem) : MetaM Problem := do
    let found ← if datatypes then Datatypes.detect problem else pure #[]
    return { problem with datatypes := found }
  let problem ← withDatatypes problem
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
private def withNegatedGoal (k : Expr → Expr → TacticM α) : TacticM α := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless ← isProp target do throwError "vampire: the goal is not a proposition"
    withLocalDeclD `negatedGoal (mkNot target) fun h => k target h

/-- Heads of the conclusions of explicitly requested theorems that are named
definitions (not class operations). Goal preparation keeps them folded so
that such a premise still matches the goal, as `vampire` does. -/
private def foldedHeads (request : Premise.Request) : TacticM (Array Name) := do
  let mut heads := #[]
  for term in request.terms do
    unless term.raw.isIdent do continue
    if ((← getLCtx).findFromUserName? term.raw.getId).isSome then continue
    let some name ← (try some <$> resolveGlobalConstNoOverload term catch _ => pure none) | continue
    let some info := (← getEnv).find? name | continue
    unless ← isProp info.type do continue
    let head ← forallTelescope info.type fun _ body => pure body.getAppFn
    if let .const head _ := head then
      if (← getProjectionFnInfo? head).isSome then continue
      -- Only definitions: a connective (`Eq`, `Iff`) as the head would stop
      -- goal preparation for every equation or equivalence in the list.
      unless (← getEnv).find? head |>.any (·.isDefinition) do continue
      unless heads.contains head do heads := heads.push head
  return heads

/-- Introduce the main goal's binders (`GoalPreparation`). Returns the
definitions unfolded to expose them, and the request with the introduced
hypotheses as goal premises. -/
private def prepareMainGoal (request : Premise.Request) : TacticM (Array Name × Premise.Request) := do
  let (binders, prepared, definitions) ←
    GoalPreparation.introduceFirstOrderGoal (← getMainGoal) (← foldedHeads request)
  replaceMainGoal [prepared]
  return (definitions, { request with goalBinders := request.goalBinders ++ binders })

/-- Facts that relate folded and unfolded definitions in the ground facts:
expanded copies and defining
equations of definitions unfolded in the goal or used on only one side
(`DefinitionAlignment`, e.g. `(f ⊔ g) x = f x ⊔ g x`), definitional inverses,
and coercion facts (`CoercionNormalization`). `labels` recovers the sources'
original labels, which tell local facts from premises.

In the `grind` unfolding mode the facts stay folded above the reducible
boundary, so this is where folded and unfolded forms meet: Lean's equation
lemmas of the applied definitions (`equationClosure`, then on regardless of
`vampire.irEquationClosure`) and the applied membership forms, on the focused
route too, which there gets nothing else from here. All of them are put in
the same reducible normal form as the other facts. -/
private def alignedFacts (problem : Problem) (labels : Std.HashMap Name String)
    (definitions : Array Name) (focused : Bool := false) : MetaM (Array Source) := do
  let grind ← SourceNormalization.grindMode
  let ground := problem.facts.filter (·.tyParams.isEmpty)
  let facts := ground.map fun fact => ({ name := fact.name, statement := fact.statement } : Source)
  -- Structural instances unfold to what they lift or construct; first, so
  -- that the alignment below also sees the operations they expose.
  let unfoldings ← Instances.instanceUnfoldings facts
  -- Opaque sets: what membership in a set operation means.
  let memberships ← if vampire.irSetsAsPredicates.get (← getOptions) then pure #[]
    else Instances.membershipUnfoldings facts
  let lemmas : Array Lemma := ground.filterMap (fun fact => do
      let proof ← fact.proof?
      let label := labels.getD fact.name fact.name.toString
      let label := if fact.role == .negatedConjecture then Export.Internal.negatedGoalLabel else label
      return ⟨⟨proof, fact.statement, .leaf label⟩, #[]⟩) ++
    (unfoldings ++ memberships).filterMap fun source => do
      return ⟨⟨← source.proof?, source.statement, .leaf source.name.toString⟩, #[]⟩
  let goalDefinitions := " ".intercalate (definitions.toList.map toString)
  let extra ← if lemmas.isEmpty || focused then pure #[] else
    -- The same view of sets as the collection (`goalSources`): with opaque
    -- sets, the plan must not open membership into an application.
    withOptions (fun options => (options.set `vampire.goalDefinitions goalDefinitions).setBool
        `vampire.opaqueSets !(vampire.irSetsAsPredicates.get options)) do
      let aligned ← try Export.DefinitionAlignment.extend lemmas catch _ => pure #[]
      let coercions ← try Export.CoercionNormalization.extend lemmas catch _ => pure #[]
      pure (aligned ++ coercions)
  let extra := extra.map sourceOf
  -- Small definitions all these facts expose (`id x`, which the alignment's
  -- `Equiv.refl α x = id x` does), with their equations.
  let goals := ground.filterMap fun fact =>
    if fact.role == .negatedConjecture then some ({ name := fact.name, statement := fact.statement } : Source)
    else none
  let definitionEquations ← if !focused && vampire.irDefinitionEquations.get (← getOptions) then
      Instances.definitionEquations (facts ++ unfoldings ++ memberships ++ extra) goals
    else pure #[]
  -- Lean's equations of every definition all these facts apply, and the
  -- constructor forms of their closed values.
  let closure ← if grind || vampire.irEquationClosure.get (← getOptions) then
      Instances.equationClosure (facts ++ unfoldings ++ memberships ++ extra ++ definitionEquations)
        (propositions := grind) (realize := !focused)
    else pure #[]
  trace[vampire] "vampire: {extra.size} definition alignment and coercion facts, \
    {unfoldings.size} instance unfoldings, {memberships.size} membership \
    unfoldings, {definitionEquations.size} definition equations, {closure.size} equation closure facts"
  -- `grind` mode: class operations at concrete instances with inline fields,
  -- which no definition's equation lemma covers.
  let fields ← if !grind then pure #[] else do
    let equations ← UnfoldingPlan.fieldEquations ((facts ++ closure).map (·.statement))
    pure <| equations.mapIdx fun i (statement, proof) =>
      ({ name := Name.mkSimple s!"field_equation_{i}", statement, proof? := some proof } : Source)
  trace[vampire] "vampire: {fields.size} field equations"
  let result := unfoldings ++ memberships ++ extra ++ definitionEquations ++ closure ++ fields
  if !grind then return result
  result.mapM fun source => do
    return { source with statement := ← (try SourceNormalization.unfoldReducible source.statement
                                          catch _ => pure source.statement) }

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

/-- Export a refutable negated equality when Lean can cheaply check its
sides by reflexivity. Replay still checks the solver's refutation. -/
private def foldDefinitionalGoal (source : Source) : MetaM Source := do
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

/-- Collect, translate and render the problem for the negated goal `h`.
Throws `goalDroppedMessage` if the negated goal cannot be translated with the
other facts: without it, the problem has no refutation to find. -/
private def exportGoalOnce (request : Premise.Request) (h : Expr) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none)
    (variantsOut? : Option (IO.Ref (Array (Problem × Output))) := none) (focused : Bool := false)
    (cache? : Option GoalCache := none) :
    TacticM (Translation × Output × Array Expr) := do
  let lemmasRef ← match lemmasOut? with
    | some ref => pure ref
    | none => IO.mkRef #[]
  let (sources, inhabitants) ← goalSources request h.fvarId! definitions lemmasRef focused cache?
  let labels := (← lemmasRef.get).foldl (fun m l => m.insert (sourceOf l).name l.deriv.toString) {}
  let options ← getOptions
  let instances := vampire.irInstances.get options
  let monomorphize := vampire.irInstanceMode.get options == "monomorphize"
  let fixedLevels ← Term.getLevelNames
  -- Focused facts also use the same constructor reductions before packing
  -- dependent terms or generating equations with a folded left side.
  let mode := SourceNormalization.unfoldMode options
  let sources ← if mode != .perFact then sources.mapM fun source => do
      return { source with statement := ← UnfoldingPlan.reduceConstructorFact source.statement }
    else pure sources
  let sources ← sources.mapM fun source => liftMetaM (foldDefinitionalGoal source)
  let sources ← if focused then pure sources
    else sources.mapM fun source => liftMetaM (SubtypeProjection.encodeGoal source)
  -- The collected premises and hypotheses, before any generated law.
  let collected : Std.HashSet Name := sources.foldl (fun set source => set.insert source.name) {}
  let sources := sources ++ (← Structures.nonemptyLaws sources)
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
  -- Relativize indexed domains before instance grounding can drop their binders.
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
  let sources ← if !instances then pure sources
    else if monomorphize then
      Instances.canonicalize (← Instances.monomorphize sources fixedLevels
        (typeFallback := collected.contains))
    else do
      -- Equations: keep the facts polymorphic and export the definitional
      -- equalities between their instance terms and the problem's.
      let sources ← Instances.canonicalize sources
      pure (sources ++ (← Instances.instanceEquations sources fixedLevels))
  let sources ← if !focused && vampire.irGuardedCarriers.get options then
      GuardedCarriers.comparisonBridges sources
    else pure sources
  -- Specializing constants to their ground instances would hide the
  -- problem's operations from the polymorphic facts in the equations mode.
  let erasedInstances := instances && !monomorphize && vampire.irEraseInstanceSorts.get options
  let translation ← translate sources { specializeInstances := instances && monomorphize
                                        opaqueSets := !vampire.irSetsAsPredicates.get options
                                        erasedInstances }
    fixedLevels
  let route := if focused then "focused route" else "wide route"
  logTranslation route "initial" sources.size translation
  for (name, reason) in translation.rejected do
    trace[vampire.routes] "{route} dropped {name} during export: {reason}"
    logWarning m!"vampire: dropped {name}: {reason}"
  let goals := sources.filterMap fun source =>
    if source.role == .negatedConjecture then some source.name else none
  if let some (name, reason) := translation.rejected.find? (goals.contains ·.1) then
    throwError "{goalDroppedMessage} ({name}): {reason}"
  -- Universes are left out of the TF1 export: a universe-polymorphic fact may
  -- be used at types of any universes. A fact whose type parameters cannot be
  -- instantiated independently (a fixed universe, or a level shared by two
  -- parameters) is made ground first, at the types it meets
  -- (`IR/Monomorphize`). The proof is made ground after the search
  -- (`refuteRendering`). With `vampire.irGroundUniverses`, the whole problem
  -- is made ground before the search instead.
  -- Align definitions over the ground facts; translate again with the new
  -- facts, so that they share the signature. Then render.
  let config : ReifyConfig := { specializeInstances := instances && monomorphize
                                opaqueSets := !vampire.irSetsAsPredicates.get options
                                erasedInstances }
  let finish (problem : Problem) : TacticM (Problem × Output) := do
    let aligns := vampire.irAlignDefinitions.get options && (!focused || mode == .grind)
    let problem ← if !aligns then pure problem else do
      let extra ← alignedFacts problem labels definitions focused
      if extra.isEmpty then pure problem else do
        let facts := problem.facts.map fun fact =>
          ({ name := fact.name, role := fact.role, statement := fact.statement, proof? := fact.proof? } : Source)
        let retranslated ← translate (facts ++ extra) config fixedLevels
        logTranslation route "alignment" (facts.size + extra.size) retranslated
        for (name, reason) in retranslated.rejected do
          trace[vampire] "vampire: dropped alignment fact {name}: {reason}"
        pure retranslated.problem
    renderProblem (if focused then pruneAssertions problem else problem)
  let p := translation.problem
  let levels ← p.sortLevels
  -- The datatype laws are never rendered: they do not make a problem mixed.
  let mixed := !p.facts.all (fun fact => fact.role == .law || fact.tyParams.isEmpty) &&
    !levels.all (· == Level.one)
  let (problem, output) ← if !mixed then finish p
    else if vampire.irGroundUniverses.get options then do
      trace[vampire] "vampire: sorts at levels {levels}: ground instances of polymorphic facts"
      finish (← p.monomorphize fixedLevels)
    else do
      trace[vampire] "vampire: sorts at levels {levels}: universe-free TF1, restricted facts ground"
      let primary ← finish (← p.monomorphize fixedLevels (select := fun fact => !fact.universeFree fixedLevels))
      -- The ground problem as a second variant: either can be the better
      -- search (TH1 is weaker than TH0 and its first-order encoding, while
      -- the ground instances may miss the ones a proof needs).
      if let some out := variantsOut? then
        try out.modify (·.push (← finish (← p.monomorphize fixedLevels)))
        catch e => trace[vampire] "vampire: no ground variant: {e.toMessageData}"
      pure primary
  return ({ translation with problem }, output, inhabitants)

/-- `exportGoalOnce`. If the export drops the negated goal, the problem is
exported again without the unfolding plan: the plan's expansions are the
usual reason a goal no longer fits the other facts. If the goal is still
dropped, the export fails rather than search a problem without a goal. -/
private def exportGoal (request : Premise.Request) (h : Expr) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none)
    (variantsOut? : Option (IO.Ref (Array (Problem × Output))) := none) (focused : Bool := false)
    (cache? : Option GoalCache := none) :
    TacticM (Translation × Output × Array Expr) := do
  let saved ← saveState
  try exportGoalOnce request h definitions lemmasOut? variantsOut? focused cache?
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    unless (← error.toMessageData.toString).startsWith goalDroppedMessage &&
        SourceNormalization.unfoldMode (← getOptions) == .plan do
      throw error
    let messages := (← getThe Core.State).messages
    saved.restore
    if let some cache := cache? then cache.clear
    modifyThe Core.State fun s => { s with messages }
    let route := if focused then "focused route" else "wide route"
    trace[vampire.routes] "{route}: {error.toMessageData}; exporting again without the unfolding plan"
    withOptions (·.setBool `vampire.unfoldingPlan false) <|
      exportGoalOnce request h definitions lemmasOut? variantsOut? focused cache?

/-- Run an observational action on the prepared goal, then restore the goal. -/
private def observePreparedGoal (request : Premise.Request)
    (k : Premise.Request → Expr → Array Name → TacticM Unit) : TacticM Unit := do
  let saved ← saveState
  try
    let (definitions, request) ← prepareMainGoal request
    withNegatedGoal fun _ h => k request h definitions
  finally
    let messages := (← getThe Core.State).messages
    saved.restore
    modifyThe Core.State fun s => { s with messages }

/-- The first-order encoding of a higher-order problem (`IR/Encoding`), as a
second attempt, if `vampire.irEncoding` is set. -/
def encodedAttempt? (problem : Problem) (output : Output) : MetaM (Option (Problem × Output)) := do
  unless output.dialect.higherOrder && vampire.irEncoding.get (← getOptions) do return none
  let some encoded ← (try Encoding.encode problem catch error => do
      trace[vampire] "vampire: no first-order encoding: {error.toMessageData}"
      pure none) | return none
  -- TF0 for a ground encoding, TF1 for a polymorphic one.
  let dialect := if encoded.facts.any (·.tyParams.size > 0) then Dialect.tf1 else .tf0
  match encoded.toTPTP dialect with
  | .ok output => return some (encoded, output)
  | .error e =>
    trace[vampire] "vampire: the first-order encoding is not {dialect}: {e}"
    return none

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

/-- Search, decode, validate and replay one rendering of the problem: a proof
of `False`. Each search draws its time from `clock`. A higher-order search
starts with the alternate strategy (extensionality by abstraction) if
`alternate`; the other one is its retry after `GaveUp`. -/
private partial def refuteRendering (executable : String) (problem : Problem) (output : Output)
    (inhabitants : Array Expr) (fixedLevels : List Name) (route : String) (clock : SearchClock)
    (models : ModelVerdicts) (log? : Option RouteLog := none) (alternate : Bool := false) :
    MetaM Expr := do
    let route := s!"{route}/{output.dialect}"
    reportRendering log? route problem output
    let options ← getOptions
    let arguments (output : Output) (abstraction : Bool) :=
      replayArguments options output.dialect abstraction (datatypes := !output.datatypes.isEmpty)
    let search (output : Output) (abstraction : Bool) : MetaM String := do
      let extraArgs := arguments output abstraction
      let query := (output.text, extraArgs)
      if let some verdict := (← models.get)[query]? then
        routeMessage log? m!"{route} reused SZS status {verdict} for identical input and options"
        return s!"% SZS status {verdict}"
      let limit? ← clock.available
      if !(← clock.canSearch) then
        throwError "{budgetExhaustedMessage} ({output.dialect})"
      let tag := s!"{output.dialect}-{hash output.text % 100000}"
      let portfolio := (Array.range extraArgs.size).reverse.findSome? (fun i =>
        if extraArgs[i]! == "--mode" || extraArgs[i]! == "-m" then extraArgs[i + 1]? else none)
      let portfolio := portfolio == some "portfolio" || portfolio == some "casc"
      let mut stdout ← clock.timed <| runVampire executable output.text (limit?.getD 0)
        (extraArgs := extraArgs) (tag := tag) (allowLostPortfolioOutput := portfolio)
      if portfolio && lostPortfolioOutput stdout && (← clock.canSearch) then
        routeMessage log? m!"{route} retrying without portfolio after Vampire lost its worker output"
        let remaining := (← clock.available).getD 0
        stdout ← clock.timed <| runVampire executable output.text remaining
          (extraArgs := extraArgs ++ #["--mode", "vampire"]) (tag := tag ++ "-single")
      let verdict := searchStatus stdout
      if verdict == "Satisfiable" || verdict == "CounterSatisfiable" then
        models.modify (·.insert query verdict)
      return stdout
    let stdout ← routeStage log? route "search" do
      let first := alternate && output.dialect.higherOrder
      let mut stdout ← search output first
      let mut status := searchStatus stdout
      -- With its default, Vampire gives up on higher-order goals that need
      -- function extensionality (`(∀ x, f x = g x) → P f → P g`); retry with
      -- extensionality by abstraction. Not the default: its non-ground
      -- `negative_extensionality` steps are printed without a certificate.
      if output.dialect.higherOrder && status == "GaveUp" &&
          arguments output first != arguments output !first && (← clock.canSearch) then
        stdout ← search output !first
        status := searchStatus stdout
      unless refutationStatuses.contains status do
        throwError "vampire: Vampire did not find a proof ({output.dialect}, SZS status {status})"
      return stdout
    let retry? ← if ← clock.canSearch then pure (some (fun output => search output false)) else pure none
    let (problem, output, decoded) ← routeStage log? route "proof decoding" <|
      decodeSearchProof problem output stdout retry?
    -- A universe-free TF1 proof over sorts outside `Type` has no polymorphic
    -- Lean counterpart. Its ground occurrences are the instances it uses:
    -- make the problem ground at those, prove it again in TF0/TH0, and
    -- replay that proof.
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
                (routeStage log? route "proof-directed ground export" (groundExport candidate)) then
              match ← observing (clock.slice cap fun slice =>
                refuteRendering executable ground groundOutput inhabitants fixedLevels
                  s!"{route}/ground/cited" slice models log?) with
              | .ok proof => return proof
              | .error error =>
                if error.isInterrupt || error.isRuntime then throw error
                routeMessage log? m!"{route} retrying ground export with all premises"
            saved.restore
        let (ground, groundOutput) ← routeStage log? route "ground export" (groundExport problem)
        trace[vampire] "vampire: {output.dialect} proof found; proving its ground instance in {groundOutput.dialect}"
        return ← refuteRendering executable ground groundOutput inhabitants fixedLevels s!"{route}/ground"
          clock models log?
    let replayed ← observing <| routeStage log? route "replay" do
      decoded.validate problem
      let proof ← try Replay.replay problem output decoded fixedLevels inhabitants
        catch error =>
          if error.isInterrupt || error.isRuntime then throw error
          unless vampire.deferInhabitants.get options && (← lostForInhabitants error) do throw error
          -- Classes (`CompleteLattice ι`) are never the sort of a Skolem
          -- witness; assuming them would only add empty cases.
          let types ← (← Replay.missingSorts problem output inhabitants).filterM fun type =>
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
    | .ok proof => return proof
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
        let some ground ← candidate.closedUnaryInstance? fixedLevels |
          throwError "no compatible closed instance"
        renderProblem ground (datatypes := !output.datatypes.isEmpty)) | throw error
      unless groundOutput.dialect == .tf0 do throw error
      routeMessage log? m!"{route} retrying an independently grounded instance after replay"
      match ← observing (clock.slice cap fun slice =>
        refuteRendering executable ground groundOutput inhabitants fixedLevels
          s!"{route}/ground/replay" slice models log?) with
      | .ok proof => return proof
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
    (fixedLevels : List Name) (clock : SearchClock) (models : ModelVerdicts) : TacticM Expr := do
  let executable ← vampireExecutable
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
        refuteRendering executable problem rendering inhabitants fixedLevels s!"wide route {i + 1}"
          clock models logs[i]! alternate
    catch error =>
      if !error.isInterrupt && !error.isRuntime then
        trace[vampire] "vampire: {rendering.dialect} attempt failed in {declName}: {error.toMessageData}"
        if i == 0 && (← firstError.get).isNone then firstError.set (some error)
        if (← refutedError.get).isNone && !(← searchFailed error) then
          refutedError.set (some error)
        if !parallel && vampire.deferInhabitants.get options && (← lostForInhabitants error) &&
            !(← Replay.missingSorts problem rendering inhabitants).isEmpty then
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
  -- The datatype pass races the native rendering (`datatypeAttempt?`).
  if let some datatypeAttempt ← datatypeAttempt? problem output then
    attempts := attempts.push datatypeAttempt
  return attempts

/-- Refute the (prepared) main goal: export, search, decode, validate and
replay, then close it by `Classical.byContradiction`. Every search draws
from `clock`: the focused route at most one second of it, the wide route
the rest. -/
private def refuteMainGoal (request : Premise.Request) (definitions : Array Name)
    (missing : IO.Ref (Array Expr)) (clock : SearchClock)
    (lostOn? : Option (IO.Ref (Option Bool)) := none)
    (retryAlternative? : Option Bool := none) : TacticM Unit := do
  let goal ← getMainGoal
  let fixedLevels ← Term.getLevelNames
  let (target, proof) ← withNegatedGoal fun target h => do
    let options ← getOptions
    let models : ModelVerdicts ← IO.mkRef {}
    -- With at most a second left, the wide route keeps all of it. A retry
    -- under `Nonempty` assumptions skips it: the lost refutation came from
    -- a wide path (`retryAlternative?`).
    if vampire.focusedSearch.get options && (← clock.available).all (· > 1000) &&
        retryAlternative?.isNone then
      let saved ← saveState
      let focused ← observing do
        let lemmas ← IO.mkRef #[]
        let (translation, output, inhabitants) ← exportStage "focused route" <|
          exportGoal request h definitions (lemmasOut? := some lemmas) (focused := true)
        if vampire.directProof.get options then
          if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
            trace[vampire.routes] "focused route closed the goal in Lean"
            return mkApp h direct
        let executable ← vampireExecutable
        clock.slice 1000 fun clock =>
          refuteRendering executable translation.problem output inhabitants fixedLevels "focused route"
            clock models
      match focused with
      | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        saved.restore (restoreInfo := false)
    let lemmas ← IO.mkRef #[]
    let variants ← IO.mkRef #[]
    -- The wide and equations routes share the goal's preparation.
    let cache ← GoalCache.new
    let (translation, output, inhabitants) ← exportStage "wide route" <|
      exportGoal request h definitions lemmas variants (cache? := some cache)
    -- Easy goals are closed from the selected facts without Vampire.
    if vampire.directProof.get (← getOptions) then
      if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
        trace[vampire] "vampire: proved without translation"
        return (target, ← mkLambdaFVars #[h] (mkApp h direct))
    -- The native rendering, then the first-order encoding of a higher-order
    -- problem. The first proof that replays is used; if none does, the
    -- native rendering's failure is reported.
    let mut attempts ← renderingAttempts translation.problem output (← variants.get)
    -- The sorts without inhabitation evidence, over every rendering: the
    -- proof that fails may come from any of them, with sorts of its own.
    -- The alternative instance mode (`vampire.irAlternativeAttempt`): the same
    -- goal exported in the other `vampire.irInstanceMode`, by default ground
    -- instances (`monomorphize`) behind the polymorphic `equations` export.
    -- It races the others in parallel mode; otherwise it is exported and
    -- searched only once they have failed, with the time they left (at least
    -- `vampire.irAlternativeShare` percent of the clock).
    let options ← getOptions
    let alternativeMode :=
      if vampire.irInstanceMode.get options == "monomorphize" then "equations" else "monomorphize"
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
    let alternativeAttempt : TacticM (Option (Array (Problem × Output))) := do
      let saved ← saveState
      try
        let alternativeVariants ← IO.mkRef #[]
        let (alternative, rendering, _) ← exportStage s!"{alternativeMode} route" <|
          withOptions (·.set `vampire.irInstanceMode alternativeMode) <|
            exportGoal request h definitions (variantsOut? := some alternativeVariants)
              (cache? := some cache)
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
      for type in ← Replay.missingSorts problem rendering inhabitants do
        unless ← missingTypes.anyM (isDefEq · type) do missingTypes := missingTypes.push type
    missing.set missingTypes
    -- In sequential mode the other renderings leave the alternative path
    -- `vampire.irAlternativeShare` percent of a finite clock: a timeout there
    -- would otherwise spend all of it.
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
      match ← observing (refuteAttempts alternative inhabitants fixedLevels clock models) with
      | .ok proof => return (target, ← mkLambdaFVars #[h] proof)
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        unless ← clock.canSearch do throw error
    let available := (← clock.available).getD 0
    let reserve := if sequentialAlternative && clock.finite && alternativeFirst.isNone &&
        retryAlternative? != some false then
        available * vampire.irAlternativeShare.get options / 100
      else 0
    let attemptsResult ← observing <|
      if reserve > 0 then
        clock.slice (available - reserve) fun clock => refuteAttempts attempts inhabitants fixedLevels clock models
      else refuteAttempts attempts inhabitants fixedLevels clock models
    let falseProof ← match attemptsResult with
      | .ok proof => pure proof
      | .error error =>
        if error.isInterrupt || error.isRuntime then throw error
        if ← lostForInhabitants error then noteLost false; throw error
        if !sequentialAlternative || alternativeFirst.isSome then throw error
        unless ← clock.canSearch do throw error
        let some alternative ← alternativeAttempt | throw error
        trace[vampire.routes] "trying the {alternativeMode} route after: {error.toMessageData}"
        match ← observing (refuteAttempts alternative inhabitants fixedLevels clock models) with
        | .ok proof => pure proof
        | .error alternativeError =>
          if alternativeError.isInterrupt || alternativeError.isRuntime then throw alternativeError
          if ← lostForInhabitants alternativeError then noteLost true
          throw error
    return (target, ← mkLambdaFVars #[h] falseProof)
  let proof := mkApp2 (mkConst ``Classical.byContradiction) target proof
  let proof ← instantiateMVars proof
  if proof.hasSorry then
    throwError "vampire: the reconstructed proof contains `sorry`"
  unless ← isDefEq (← inferType proof) target do
    throwError "vampire: the reconstructed proof does not prove the goal"
  goal.assign proof
  replaceMainGoal []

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
private partial def refuteWithAssumptions (request : Premise.Request) (definitions : Array Name)
    (depth : Nat) (clock : SearchClock) : TacticM Unit := do
  let missing ← IO.mkRef #[]
  let lostOn ← IO.mkRef none
  let saved ← saveState
  try
    refuteMainGoal request definitions missing clock (lostOn? := some lostOn)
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
      refuteMainGoal request definitions (← IO.mkRef #[]) clock
        (retryAlternative? := ← lostOn.get)
      for (outer, type, assumed) in chain.reverse do
        if let some empty ← EmptyDomains.discharge outer type assumed (preserve := preserve) then
          trace[vampire] "vampire: proving the case where {type} is empty"
          setGoals [empty]
          proveMainGoal { request with lenient := true } definitions (depth + 1) clock
      setGoals []
    catch fallback =>
      if fallback.isInterrupt || fallback.isRuntime then throw fallback
      trace[vampire] "vampire: the refutation with assumed inhabitants failed: {fallback.toMessageData}"
      throw error

/-- Split the main goal with its constructors or an `@[ext]` lemma
(`GoalDecomposition`), at most `limit` branches, and prove each branch with
`proveMainGoal`. The branches share `clock` equally among those still to
prove. False if the goal does not split; a failed branch throws. -/
private partial def proveDecomposed (request : Premise.Request) (definitions : Array Name)
    (depth limit : Nat) (clock : SearchClock) : TacticM Bool := do
  let goal ← getMainGoal
  let branches? ← match ← GoalDecomposition.split? goal limit with
    | some branches => pure (some branches)
    | none => GoalDecomposition.extensionality? goal limit (← Term.getDeclName?)
  let some branches := branches? | return false
  trace[vampire] "vampire: decomposed the goal into {branches.size} branch(es)"
  if let some left ← clock.available then
    trace[vampire.routes] "goal decomposition: {branches.size} branch(es) share {left} ms"
  for h : i in [:branches.size] do
    setGoals [branches[i]]
    let prove := proveMainGoal { request with lenient := true } definitions (depth + 1)
    match ← clock.available with
    | none => prove clock
    | some left => clock.slice (left / (branches.size - i)) prove
  setGoals []
  return true

/-- Race the main attempt (`refuteWithAssumptions`) against the decomposition
(`proveDecomposed`) of the same prepared goal, each in its own tactic state.
The first proof wins and cancels the other worker with its prover processes.
The decomposition gets its processors first (`vampire.decompositionProcessors`
percent, rounded up, of `processors`); the main attempt the rest, at least
one. Each may use the whole clock, which is charged the longer of the two. -/
private partial def raceDecomposition (request : Premise.Request) (definitions : Array Name)
    (depth limit : Nat) (clock : SearchClock) (processors : Nat) : TacticM Unit := do
  let share := min 100 (vampire.decompositionProcessors.get (← getOptions))
  let splitProcessors := max 1 (min (processors - 1) ((processors * share + 99) / 100))
  let mainProcessors := max 1 (processors - splitProcessors)
  trace[vampire.routes] "racing goal decomposition ({splitProcessors} processors) \
    against the main attempt ({mainProcessors})"
  let forks ← clock.fork 2
  let main : TacticM Unit :=
    withOptions (Export.Internal.Processors.withBudget · mainProcessors) <|
      refuteWithAssumptions request definitions depth forks[0]!
  let split : TacticM Unit :=
    withOptions (Export.Internal.Processors.withBudget · splitProcessors) do
      unless ← proveDecomposed request definitions depth limit forks[1]! do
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
    (depth : Nat) (clock : SearchClock) : TacticM Unit := do
  let (opened, request) ← prepareMainGoal request
  let definitions := opened.foldl (fun names n => if names.contains n then names else names.push n) inherited
  let options ← getOptions
  let limit := min 8 (vampire.decompositionGoalLimit.get options)
  let decomposes := vampire.decomposeGoals.get options && depth < 2 && limit > 0
  let candidate ← if decomposes then
      pure ((← observing? (GoalDecomposition.isCandidate (← getMainGoal))).getD false)
    else pure false
  let processors := Export.Internal.Processors.budget options
  if candidate && vampire.parallel.get options && processors > 1 then
    return ← raceDecomposition request definitions depth limit clock processors
  let reserve ← if candidate then
    pure ((← clock.available).getD 0 * min 100 (vampire.decompositionReserve.get options) / 100)
  else pure 0
  let saved ← saveState
  try
    if reserve == 0 then
      refuteWithAssumptions request definitions depth clock
    else
      let main := (← clock.available).getD 0 - reserve
      trace[vampire.routes] "holding back {reserve} ms of {main + reserve} ms for goal decomposition"
      clock.slice main (refuteWithAssumptions request definitions depth)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    unless decomposes do throw error
    saved.restore
    try
      unless ← proveDecomposed request definitions depth limit clock do throw error
    catch fallback =>
      if fallback.isInterrupt || fallback.isRuntime then throw fallback
      trace[vampire] "vampire: the decomposed goal failed: {fallback.toMessageData}"
      throw error

end

elab_rules : tactic
  | `(tactic| vampire_export $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    observePreparedGoal request fun request h definitions => do
      let variants ← IO.mkRef #[]
      let (translation, output, _) ← exportGoal request h definitions (variantsOut? := some variants)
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
    observePreparedGoal request fun request h definitions => do
      let (translation, output, _) ← exportGoal request h definitions
      let stdout ← runVampire (← vampireExecutable) output.text
      let status := (szsStatus? stdout).getD "Unknown"
      logInfo m!"vampire: {output.dialect}, SZS status {status}"
      -- The datatype pass matters only where the plain search fails.
      if refutationStatuses.contains status then return
      if let some (_, datatyped) ← datatypeAttempt? translation.problem output then
        let stdout ← runVampire (← vampireExecutable) datatyped.text
          (extraArgs := #["--proof", "off"] ++ datatypeArguments datatyped)
        logInfo m!"vampire: {datatyped.dialect} with datatypes, SZS status {(szsStatus? stdout).getD "Unknown"}"
  | `(tactic| vampire_decode $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    observePreparedGoal request fun request h definitions => do
      let (translation, output, _) ← exportGoal request h definitions
      let executable ← vampireExecutable
      let search (output : Output) (tag := "") := runVampire executable output.text
        (extraArgs := proofArguments output.dialect ++ datatypeArguments output) (tag := tag)
      let stdout ← search output
      let status := (szsStatus? stdout).getD "Unknown"
      unless refutationStatuses.contains status do
        logInfo m!"vampire: {output.dialect}, SZS status {status}, no proof"
        return
      let (problem, _, proof) ← decodeSearchProof translation.problem output stdout
        (some fun output => search output "typed-proof")
      proof.validate problem
      logInfo m!"vampire: {output.dialect}, SZS status {status}, \
        {proof.steps.size} steps, {proof.symbols.size} prover symbols"
  | `(tactic| vampire $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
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
    Cache.withCache text do
      -- Before any race: the index must not be built inside a worker.
      AttributeLemmas.warmRewriteIndex
      -- One search clock for the whole call, after the call's own settings.
      proveMainGoal request #[] 0 (← SearchClock.create (← getOptions))

end VampireHammer.IR
