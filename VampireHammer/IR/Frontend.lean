import VampireHammer.Lemma
import VampireHammer.IR.Check
import VampireHammer.IR.Reify
import VampireHammer.IR.Instances
import VampireHammer.IR.Structures
import VampireHammer.IR.Datatypes
import VampireHammer.IR.Fibers
import VampireHammer.IR.Encoding
import VampireHammer.IR.Cache
import VampireHammer.IR.Monomorphize
import VampireHammer.IR.Interpret
import VampireHammer.IR.TPTP
import VampireHammer.IR.Proof.Validate
import VampireHammer.IR.Replay
import VampireHammer.IR.IteAxioms
import VampireHammer.Premise
import VampireHammer.Export.Premises
import VampireHammer.Export.Processors
import VampireHammer.Export.Parallel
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

structure Translation where
  problem : Problem
  /-- Sources that could not be translated faithfully, with the reason. -/
  rejected : Array (Name × MessageData) := #[]

/-- Whether the interpretation of a fact is definitionally equal to its source. -/
private def roundTrips (sig : Signature) (fact : Fact) : MetaM Bool := do
  let interpreted ← sig.interpFact fact
  if ← withNewMCtxDepth <| isDefEq interpreted fact.statement then return true
  -- Up to the `Decidable` instances of conditionals, which replay bridges
  -- (`ite_eq_ite'`): interpretation synthesizes them again, possibly at an
  -- unfolded type (`Option α` for `WithTop α`).
  let classical (e : Expr) : Expr := e.replace fun e =>
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      some (mkAppN e.getAppFn #[args[0]!, args[1]!,
        mkApp (mkConst ``Classical.propDecidable) args[1]!, args[3]!, args[4]!])
    else none
  if (interpreted.find? (·.isConstOf ``ite)).isNone then return false
  withNewMCtxDepth <| isDefEq (classical interpreted) (classical fact.statement)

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
def instantiateUndeterminedLevels (source : Source) (fixedLevels : List Name) : MetaM Source := do
  let determined := prenexLevels source.statement
  let all := (collectLevelParams (collectLevelParams {} source.statement)
    (source.proof?.getD (.sort .zero))).params
  let undetermined := all.toList.filter fun p => !fixedLevels.contains p && !determined.contains p
  if undetermined.isEmpty then return source
  let levels := undetermined.map fun _ => Level.one
  return { source with
    statement := source.statement.instantiateLevelParams undetermined levels
    proof? := source.proof?.map (·.instantiateLevelParams undetermined levels) }

/-- Translate facts into one IR problem with a shared signature. A fact that
cannot be reified, or whose interpretation does not round-trip, is reported in
`rejected` and leaves the signature unchanged. If the built-in `ite` breaks the
round trip, the fact is retried with conditionals as atoms. -/
def translate (sources : Array Source) (config : ReifyConfig := {}) (fixedLevels : List Name := [])
    : MetaM Translation := do
  let mut state : ReifyState := {}
  let mut facts := #[]
  let mut rejected := #[]
  for source in sources do
    let source ← instantiateUndeterminedLevels source fixedLevels
    let mut configs := #[config]
    if config.iteBuiltin then configs := configs.push { config with iteBuiltin := false }
    let mut accepted := false
    let mut reasons : Array MessageData := #[]
    for cfg in configs do
      try
        let (fact, next) ← ((reifyFact source.name source.role source.statement source.proof?).run
          { config := cfg }).run state
        -- The fact must also fit the signature the earlier facts built: a
        -- symbol reified differently elsewhere would make the problem ill-typed.
        let consistent := match (({ sig := next.sig, facts := #[fact] } : Problem).check) with
          | .ok _ => none
          | .error e => some e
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

/-- Vampire options for a rendering that declares datatypes: structural
induction, and no exhaustiveness axiom, which would mention the destructors
Vampire introduces (replay has no meaning for them; induction subsumes it). -/
def datatypeArguments (output : Output) : Array String :=
  if output.datatypes.isEmpty then #[]
  else #["--induction", "struct", "--term_algebra_exhaustiveness_axiom", "off"]

/-- Vampire options that make it print a proof with the replay certificates the
decoder reads. -/
def proofArguments (dialect : Dialect) : Array String :=
  #["--proof", "tptp_ac", "--replay", "on", "--proof_extra", "replay",
    "--skolemization", "syntactic", "--newcnf", "off"] ++
  (if dialect.higherOrder then #["--avatar", "off"] else #[])

/-- Run Vampire on a TPTP problem and return its standard output. The problem
goes to stdin. Lean's cancellation and a wall-clock deadline beyond the time
limit stop Vampire and its portfolio workers (`runProcess`); a missed deadline
reads as SZS status `Timeout`. Without `extraArgs`, no proof is printed.
With `vampire.outputPath` set, the problem is saved there (with `tag` before
the extension, to keep the renderings of one call apart) and Vampire's output
beside it, with `.out` appended. -/
def runVampire (executable text : String) (timeLimit : Nat := 10)
    (extraArgs : Array String := #["--proof", "off"]) (tag : String := "") : CoreM String := do
  let base := vampire.outputPath.get (← getOptions)
  let path? : Option System.FilePath := if base.isEmpty then none
    else if tag.isEmpty then some base
    else
      let file : System.FilePath := base
      some (file.withExtension s!"{tag}.{file.extension.getD "p"}")
  if let some path := path? then
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (text ++ "\n")
  let output ← runProcess {
      cmd := executable
      args := #["--input_syntax", "tptp", "--time_limit", toString timeLimit] ++ extraArgs }
    (text ++ "\n") (proverDeadline (timeLimit * 1000))
  if let some path := path? then
    IO.FS.writeFile (path.toString ++ ".out") output.stdout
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

/-- Vampire options for a proof the IR replay supports. `naming` is the
formula-naming threshold. AVATAR stays off for polymorphic problems: a split
component over a type variable is a type quantifier inside a formula, outside
the IR's rank-1 fragment. (`proofArguments` already disables it for
higher-order problems.) -/
def replayArguments (options : Options) (dialect : Dialect) (abstraction : Bool := false)
    (datatypes : Bool := false) : Array String :=
  let naming := toString (vampire.irNaming.get options)
  let avatarOff := dialect.higherOrder || dialect.polymorphic
  -- First-order problems use Vampire's portfolio
  -- on the available cores. Scheduled strategies decode their own options,
  -- so the replay requirements are forced again inside every worker.
  let forced := "proof=tptp_ac:replay=on:skolemization=syntactic:shuffle_input=off:newcnf=off" ++
    ":proof_extra=replay:naming=" ++ naming ++ (if avatarOff then ":avatar=off" else "") ++
    (if datatypes then ":induction=struct:term_algebra_exhaustiveness_axiom=off" else "")
  let portfolio := if !dialect.higherOrder && vampire.use_portfolio.get options then
      #["--mode", "portfolio", "--cores",
        toString (Export.Internal.Processors.portfolioWorkers options),
        "--shuffle_input", "off", "--shuffle_on_schedule_repeats", "off",
        "--forced_options", forced]
    else #[]
  -- `abstraction`: extensionality by abstraction, for the retry of a
  -- higher-order search that gave up (see `refuteMainGoal`).
  let extensionality := if abstraction then #["--func_ext", "abstraction"] else #[]
  let induction := if datatypes then
      #["--induction", "struct", "--term_algebra_exhaustiveness_axiom", "off"] else #[]
  portfolio ++ proofArguments dialect ++ extensionality ++ induction ++ #["--naming", naming] ++
    (if avatarOff then #["--avatar", "off"] else #[]) ++
    ((vampire.irOptions.get options).splitOn " " |>.filter (· ≠ "") |>.toArray)

/-- Statuses that come with a refutation. -/
def refutationStatuses : List String := ["Unsatisfiable", "Theorem", "ContradictoryAxioms"]

/-- The SZS status reported in Vampire's output, if any. -/
def szsStatus? (stdout : String) : Option String :=
  stdout.splitOn "\n" |>.findSome? fun line =>
    match line.splitOn "SZS status " with
    | [_, rest] => (rest.splitOn " ").head?
    | _ => none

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

/-- The premises of a refutation of the main goal, given `negatedGoal : ¬ goal`
in the local context: the base collection, enriched (`enrichFacts`).
Also returns the closed inhabitants that hints supplied. -/
def goalSources (request : Premise.Request) (negatedGoal : FVarId) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none) :
    TacticM (Array Source × Array Expr) := do
  let opaqueSets := !vampire.irSetsAsPredicates.get (← getOptions)
  let (collection, lemmas) ← withOptions (·.setBool `vampire.opaqueSets opaqueSets) do
    let collection ← Premise.collect request negatedGoal
    let (lemmas, _) ← Export.Internal.enrichFacts (baseFacts collection) negatedGoal definitions
      (constructorProjections := true)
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
original labels, which tell local facts from premises. -/
private def alignedFacts (problem : Problem) (labels : Std.HashMap Name String)
    (definitions : Array Name) : MetaM (Array Source) := do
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
  let extra ← if lemmas.isEmpty then pure #[] else
    withOptions (·.set `vampire.goalDefinitions goalDefinitions) do
      let aligned ← try Export.DefinitionAlignment.extend lemmas catch _ => pure #[]
      let coercions ← try Export.CoercionNormalization.extend lemmas catch _ => pure #[]
      pure (aligned ++ coercions)
  trace[vampire] "vampire: {extra.size} definition alignment and coercion facts, \
    {unfoldings.size} instance unfoldings, {memberships.size} membership unfoldings"
  return unfoldings ++ memberships ++ extra.map sourceOf

/-- Collect, translate and render the problem for the negated goal `h`. -/
private def exportGoal (request : Premise.Request) (h : Expr) (definitions : Array Name := #[])
    (lemmasOut? : Option (IO.Ref (Array Lemma)) := none)
    (variantsOut? : Option (IO.Ref (Array (Problem × Output))) := none) :
    TacticM (Translation × Output × Array Expr) := do
  let lemmasRef ← match lemmasOut? with
    | some ref => pure ref
    | none => IO.mkRef #[]
  let (sources, inhabitants) ← goalSources request h.fvarId! definitions lemmasRef
  let labels := (← lemmasRef.get).foldl (fun m l => m.insert (sourceOf l).name l.deriv.toString) {}
  let options ← getOptions
  let instances := vampire.irInstances.get options
  let monomorphize := vampire.irInstanceMode.get options == "monomorphize"
  let fixedLevels ← Term.getLevelNames
  -- Laws of the structures and sets the problem mentions (`IR/Structures`).
  let sources := sources ++ (← Structures.structureLaws sources) ++ (← Structures.introLaws sources) ++
    (← Datatypes.laws sources) ++
    (← Structures.enumerationEquations sources) ++ (← Structures.numeralFacts sources) ++
    (← Instances.motiveInstances sources fixedLevels)
  let sources ← if vampire.irSetsAsPredicates.get options then pure sources
    else pure (sources ++ (← Structures.setLaws sources))
  -- Premises with binders the IR cannot quantify over (dependent instance
  -- binders, type families) are instantiated, the laws included.
  let sources ← if instances then Instances.groundUnrepresentable sources fixedLevels
    else pure sources
  -- Goal-local type families are encoded through their packed fibers.
  let sources ← Fibers.encode sources
  -- Type binders behind term binders become type parameters.
  let sources ← sources.mapM fun source => do
    try Instances.hoistTypeBinders source catch _ => pure source
  let sources ← if !instances then pure sources
    else if monomorphize then
      Instances.canonicalize (← Instances.monomorphize sources fixedLevels)
    else do
      -- Equations: keep the facts polymorphic and export the definitional
      -- equalities between their instance terms and the problem's.
      let sources ← Instances.canonicalize sources
      pure (sources ++ (← Instances.instanceEquations sources fixedLevels))
  -- Specializing constants to their ground instances would hide the
  -- problem's operations from the polymorphic facts in the equations mode.
  let translation ← translate sources { specializeInstances := instances && monomorphize
                                        opaqueSets := !vampire.irSetsAsPredicates.get options }
    fixedLevels
  for (name, reason) in translation.rejected do
    logWarning m!"vampire: dropped {name}: {reason}"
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
                                opaqueSets := !vampire.irSetsAsPredicates.get options }
  let finish (problem : Problem) : TacticM (Problem × Output) := do
    let problem ← if !vampire.irAlignDefinitions.get options then pure problem else do
      let extra ← alignedFacts problem labels definitions
      if extra.isEmpty then pure problem else do
        let facts := problem.facts.map fun fact =>
          ({ name := fact.name, role := fact.role, statement := fact.statement, proof? := fact.proof? } : Source)
        let retranslated ← translate (facts ++ extra) config fixedLevels
        for (name, reason) in retranslated.rejected do
          trace[vampire] "vampire: dropped alignment fact {name}: {reason}"
        pure retranslated.problem
    renderProblem problem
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

/-- Search, decode, validate and replay one rendering of the problem: a proof
of `False`. -/
private partial def refuteRendering (executable : String) (problem : Problem) (output : Output)
    (inhabitants : Array Expr) (fixedLevels : List Name) : MetaM Expr := do
    let options ← getOptions
    let search (abstraction : Bool) := do
      runVampire executable output.text (vampire.timeLimit.get options)
        (extraArgs := replayArguments options output.dialect abstraction
          (datatypes := !output.datatypes.isEmpty))
        (tag := s!"{output.dialect}-{hash output.text % 100000}")
    let mut stdout ← search false
    let mut status := (szsStatus? stdout).getD "Unknown"
    -- With its default, Vampire gives up on higher-order goals that need
    -- function extensionality (`(∀ x, f x = g x) → P f → P g`); retry with
    -- extensionality by abstraction. Not the default: its non-ground
    -- `negative_extensionality` steps are printed without a certificate.
    if output.dialect.higherOrder && status == "GaveUp" then
      stdout ← search true
      status := (szsStatus? stdout).getD "Unknown"
    unless refutationStatuses.contains status do
      throwError "vampire: Vampire did not find a proof ({output.dialect}, SZS status {status})"
    let decoded ← match ← decodeProof problem output stdout with
      | .ok decoded => pure decoded
      | .error e => throwError "vampire: {e}"
    -- A universe-free TF1 proof over sorts outside `Type` has no polymorphic
    -- Lean counterpart. Its ground occurrences are the instances it uses:
    -- make the problem ground at those, prove it again in TF0/TH0, and
    -- replay that proof.
    if output.dialect.polymorphic then
      let levels ← problem.sortLevels
      unless levels.all (· == Level.one) do
        let ground ← problem.monomorphize fixedLevels (extraGround := decoded.groundOccurrences)
        let (ground, groundOutput) ← renderProblem ground (datatypes := !output.datatypes.isEmpty)
        if groundOutput.dialect.polymorphic then
          throwError "vampire: the instances used by the {output.dialect} proof do not make the problem ground"
        trace[vampire] "vampire: {output.dialect} proof found; proving its ground instance in {groundOutput.dialect}"
        return ← refuteRendering executable ground groundOutput inhabitants fixedLevels
    decoded.validate problem
    Replay.replay problem output decoded fixedLevels inhabitants

/-- Refute one of several renderings of the problem. With more than one
processor and `vampire.parallel`, the attempts race (`raceMeta`): the
first-order attempts share the processors left by the higher-order ones (one
each) for Vampire's portfolio, and the first proof that replays wins and
stops the others. Otherwise they run in order. The first attempt's failure is
reported if none succeeds. -/
private def refuteAttempts (attempts : Array (Problem × Output)) (inhabitants : Array Expr)
    (fixedLevels : List Name) : TacticM Expr := do
  let executable ← vampireExecutable
  let options ← getOptions
  let declName := (← Term.getDeclName?).getD .anonymous
  let processors := Export.Internal.Processors.budget options
  let parallel := attempts.size > 1 && processors > 1 && vampire.parallel.get options
  let firstError ← IO.mkRef (none : Option Exception)
  -- Higher-order attempts get one processor each; the first-order ones share
  -- the rest for Vampire's portfolio.
  let higherOrder := (attempts.filter (·.2.dialect.higherOrder)).size
  let firstOrder := attempts.size - higherOrder
  let share := max 1 ((processors - higherOrder) / max 1 firstOrder)
  let actions := attempts.mapIdx fun i (problem, rendering) => do
    let allocation := if !parallel then processors
      else if rendering.dialect.higherOrder then 1 else share
    try
      withOptions (Export.Internal.Processors.withBudget · allocation) <|
        refuteRendering executable problem rendering inhabitants fixedLevels
    catch error =>
      if !error.isInterrupt && !error.isRuntime then
        trace[vampire] "vampire: {rendering.dialect} attempt failed in {declName}: {error.toMessageData}"
        if i == 0 then firstError.set (some error)
      throw error
  let result ← observing <| liftMetaM <|
    if parallel then Export.Internal.raceMeta actions else Export.Internal.firstSuccessfulMeta actions
  match result with
  | .ok proof => return proof
  | .error error =>
    if error.isInterrupt || error.isRuntime then throw error
    throw ((← firstError.get).getD error)

/-- Refute the (prepared) main goal: export, search, decode, validate and
replay, then close it by `Classical.byContradiction`. -/
private def refuteMainGoal (request : Premise.Request) (definitions : Array Name)
    (missing : IO.Ref (Array Expr)) : TacticM Unit := do
  let goal ← getMainGoal
  let fixedLevels ← Term.getLevelNames
  let (target, proof) ← withNegatedGoal fun target h => do
    let lemmas ← IO.mkRef #[]
    let variants ← IO.mkRef #[]
    let (translation, output, inhabitants) ← exportGoal request h definitions lemmas variants
    -- Easy goals are closed from the selected facts without Vampire.
    if vampire.directProof.get (← getOptions) then
      if let some direct ← Export.Internal.proveWithoutTranslation? target (← lemmas.get) then
        trace[vampire] "vampire: proved without translation"
        return (target, ← mkLambdaFVars #[h] (mkApp h direct))
    -- The native rendering, then the first-order encoding of a higher-order
    -- problem. The first proof that replays is used; if none does, the
    -- native rendering's failure is reported.
    let mut attempts := #[(translation.problem, output)] ++ (← variants.get)
    for (problem, rendering) in attempts do
      if let some encoded ← encodedAttempt? problem rendering then
        attempts := if vampire.irEncodingFirst.get (← getOptions) then #[encoded] ++ attempts
          else attempts.push encoded
    -- The datatype pass races the native rendering (`datatypeAttempt?`).
    if let some datatypeAttempt ← datatypeAttempt? translation.problem output then
      attempts := attempts.push datatypeAttempt
    -- The sorts without inhabitation evidence, over every rendering: the
    -- proof that fails may come from any of them, with sorts of its own.
    let mut missingTypes := #[]
    for (problem, rendering) in attempts do
      for type in ← Replay.missingSorts problem rendering inhabitants do
        unless ← missingTypes.anyM (isDefEq · type) do missingTypes := missingTypes.push type
    missing.set missingTypes
    let falseProof ← refuteAttempts attempts inhabitants fixedLevels
    return (target, ← mkLambdaFVars #[h] falseProof)
  let proof := mkApp2 (mkConst ``Classical.byContradiction) target proof
  let proof ← instantiateMVars proof
  if proof.hasSorry then
    throwError "vampire: the reconstructed proof contains `sorry`"
  unless ← isDefEq (← inferType proof) target do
    throwError "vampire: the reconstructed proof does not prove the goal"
  goal.assign proof
  replaceMainGoal []

mutual

/-- Refute the prepared main goal. If that fails while some sorts have no
inhabitation evidence, assume `Nonempty τ` for them (up to four), refute
again, and prove the cases where a used assumption fails separately
(`EmptyDomains`). -/
private partial def refuteWithAssumptions (request : Premise.Request) (definitions : Array Name)
    (depth : Nat) : TacticM Unit := do
  let missing ← IO.mkRef #[]
  let saved ← saveState
  try
    refuteMainGoal request definitions missing
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    let types := (← missing.get).extract 0 4
    unless vampire.deferInhabitants.get (← getOptions) && !types.isEmpty && depth < 4 do throw error
    saved.restore
    let goal ← getMainGoal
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
      refuteMainGoal request definitions (← IO.mkRef #[])
      for (outer, type, assumed) in chain.reverse do
        if let some empty ← EmptyDomains.discharge outer type assumed then
          trace[vampire] "vampire: proving the case where {type} is empty"
          setGoals [empty]
          proveMainGoal { request with lenient := true } definitions (depth + 1)
      setGoals []
    catch fallback =>
      if fallback.isInterrupt || fallback.isRuntime then throw fallback
      trace[vampire] "vampire: the refutation with assumed inhabitants failed: {fallback.toMessageData}"
      throw error

/-- Prove the main goal: prepare it and refute it; if that fails, split it with
its constructors or an `@[ext]` lemma (`GoalDecomposition`) and prove each
branch the same way, up to `depth` 2 and `vampire.decompositionGoalLimit`
branches per split. -/
private partial def proveMainGoal (request : Premise.Request) (inherited : Array Name)
    (depth : Nat := 0) : TacticM Unit := do
  let (opened, request) ← prepareMainGoal request
  let definitions := opened.foldl (fun names n => if names.contains n then names else names.push n) inherited
  let saved ← saveState
  try
    refuteWithAssumptions request definitions depth
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    let options ← getOptions
    let limit := min 8 (vampire.decompositionGoalLimit.get options)
    unless vampire.decomposeGoals.get options && depth < 2 && limit > 0 do throw error
    saved.restore
    let goal ← getMainGoal
    let branches? ← match ← GoalDecomposition.split? goal limit with
      | some branches => pure (some branches)
      | none => GoalDecomposition.extensionality? goal limit (← Term.getDeclName?)
    let some branches := branches? | throw error
    trace[vampire] "vampire: decomposed the goal into {branches.size} branch(es)"
    try
      for branch in branches do
        setGoals [branch]
        proveMainGoal { request with lenient := true } definitions (depth + 1)
      setGoals []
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
      let stdout ← runVampire (← vampireExecutable) output.text
        (extraArgs := proofArguments output.dialect ++ datatypeArguments output)
      let status := (szsStatus? stdout).getD "Unknown"
      unless refutationStatuses.contains status do
        logInfo m!"vampire: {output.dialect}, SZS status {status}, no proof"
        return
      let proof ← match ← decodeProof translation.problem output stdout with
        | .ok proof => pure proof
        | .error e => throwError "vampire: {e}"
      proof.validate translation.problem
      logInfo m!"vampire: {output.dialect}, SZS status {status}, \
        {proof.steps.size} steps, {proof.symbols.size} prover symbols"
  | `(tactic| vampire $[$only]? $before* $[$facts]? $after*) => withCallOptions only.isSome (before ++ after) do
    let settings := before ++ after
    let request ← requestOf facts settings only.isSome
    -- The call as written: the request part of the cache key.
    let text := toString (only.map (·.raw.prettyPrint)) ++ toString (facts.map (·.raw.prettyPrint)) ++
      toString (settings.map (·.raw.prettyPrint))
    Cache.withCache text (proveMainGoal request #[])

end VampireHammer.IR
