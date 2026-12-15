import VampireHammer

open Lean Meta Elab Tactic VampireHammer.IR

register_option fixedPremise.useReference : Bool := {
  defValue := false
  descr := "add safe instances of selected premises occurring in the reference proof"
}

namespace FixedPremiseEval

private def sameHead (left right : Expr) : Bool :=
  match left, right with
  | .const left _, .const right _ => left == right
  | .fvar left, .fvar right => left == right
  | _, _ => false

private def safeArgument (localContext : LocalContext) (proofLocals : Array FVarId)
    (target arg : Expr) : MetaM Bool := do
  if arg.hasLooseBVars || arg.hasExprMVar || arg.hasLevelMVar || arg.hasSorry ||
      arg.hasAnyFVar (fun id => (localContext.find? id).isNone || proofLocals.contains id) then
    return false
  if ← isProof arg then return false
  let safe ← IO.mkRef true
  arg.forEach fun sub => do
    unless (← safe.get) && !sub.hasLooseBVars do return
    if sub == target || (sub.isConst && (← isProof sub)) then
      safe.set false
    else if (← isProp sub) && (← withNewMCtxDepth (isDefEq sub target)) then
      safe.set false
  return ← safe.get

/-- Take the longest usable prefix of each selected premise application. A
proof argument ends the prefix before any antecedent is discharged. -/
private def instances (selected : Array Expr) (target : Expr) (proofs : List Expr) :
    MetaM (Array Expr) := do
  let localContext ← getLCtx
  let mut proofLocals := #[]
  for decl in localContext do
    if decl.isLet || (← isProp decl.type) then
      proofLocals := proofLocals.push decl.fvarId
  let mut pending := proofs
  let mut seen : Std.HashSet Expr := {}
  let mut found := #[]
  while let head :: rest := pending do
    if seen.contains head then
      pending := rest
      continue
    seen := seen.insert head
    pending := match head with
      | .app .. => head.getAppArgs.toList ++ rest
      | .lam _ domain body _ | .forallE _ domain body _ => domain :: body :: rest
      | .letE _ type value body _ => type :: value :: body :: rest
      | .mdata _ body | .proj _ _ body => body :: rest
      | _ => rest
    let fn := head.getAppFn
    unless selected.any (sameHead fn) do continue
    let mut application := fn
    for arg in head.getAppArgs do
      unless ← safeArgument localContext proofLocals target arg do break
      application := mkApp application arg
    if application != fn && !found.contains application && (← isProof application) then
      found := found.push application
  return found

private def referenceBody? (proof : Expr) : MetaM (Option Expr) := do
  let proof := proof.consumeMData
  let .const name levels := proof.getAppFn | return none
  let .thmInfo theoremInfo ← getConstInfo name | return none
  let value := theoremInfo.value.instantiateLevelParams theoremInfo.levelParams levels
  let body ← Core.betaReduce (mkAppN value proof.getAppArgs)
  if body.hasSorry then throwError "the named diagnostic reference uses 'sorry'"
  return some body

syntax fixedPremiseReference := " using " term

private def selectedHead (name : Ident) : TacticM Expr := do
  let some head ← Term.resolveId? name | throwErrorAt name "unknown premise {name.getId}"
  return head.getAppFn

private def evaluate (names : Array Ident) (reference : TacticM Expr) : TacticM Unit := do
  let mut facts ← names.mapM fun name => `(irFact| $name:ident)
  if fixedPremise.useReference.get (← getOptions) then
    let refState ← saveState
    let candidates ← try
      withMainContext do
        let selected ← names.mapM selectedHead
        let target ← getMainTarget
        let proof ← reference
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        if proof.hasSorry || proof.hasExprMVar then
          throwError "the diagnostic reference must be a complete proof"
        instances selected target (proof :: (← referenceBody? proof).toList)
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      refState.restore
      logInfo m!"reference proof unavailable: {error.toMessageData}"
      pure #[]
    let mut supplied := 0
    for candidate in candidates do
      let stem := Name.mkSimple s!"reference_instance_{facts.size}"
      let goal ← getMainGoal
      let candidateState ← saveState
      try
        let goal ← goal.withContext do
          let candidate ← instantiateMVars candidate
          if candidate.hasExprMVar || candidate.hasLevelMVar then
            throwError "unresolved metavariables in the instance"
          Meta.check candidate
          let statement ← instantiateMVars (← inferType candidate)
          if statement.hasExprMVar || statement.hasLevelMVar then
            throwError "unresolved metavariables in the instance's type"
          logInfo m!"reference instance {candidate} : {statement}"
          goal.assert stem statement candidate
        let (_, goal) ← goal.intro1P
        replaceMainGoal [goal]
        facts := facts.push (← `(irFact| $(mkIdent stem):ident))
        supplied := supplied + 1
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        candidateState.restore
        logInfo m!"skipped a reference instance: {error.toMessageData}"
    logInfo m!"reference instances supplied: {supplied}"
    VampireHammer.timingLog s!"REFERENCE_INSTANCES\t{supplied}"
  let goal ← getMainGoal
  withoutRecover <| evalTactic (← `(tactic| vampire only [$facts,*]))
  unless ← goal.isAssigned do throwError "expected Vampire to close the selected goal"
  let proof ← instantiateMVars (mkMVar goal)
  if proof.hasSorry then throwError "Vampire returned a proof using sorry"

/-- Run the real tactic on a fixed list of named premises. In diagnostic mode
the reference proof is inspected for applications of those premises only. -/
elab "fixed_premises " "[" names:ident,* "]" reference:(fixedPremiseReference)? : tactic => do
  evaluate names.getElems do
    let some reference := reference | throwError "expected a reference proof after 'using'"
    let `(fixedPremiseReference| using $term:term) := reference | throwUnsupportedSyntax
    Term.elabTermEnsuringType term (some (← getMainTarget))
  VampireHammer.timingLog "FIXED_PREMISE_PROOF_COMPLETE"

private def wasImported (env : Environment) (imports : Array Import) (premise : Name) : Bool :=
  Id.run do
    let mut pending := (imports.map (·.module)).toList
    let mut seen : Std.HashSet Name := {}
    while let moduleName :: rest := pending do
      if moduleName == premise then return true
      pending := rest
      unless seen.contains moduleName do
        seen := seen.insert moduleName
        if let some idx := env.getModuleIdx? moduleName then
          pending := (env.header.moduleData[idx]!.imports.map (·.module)).toList ++ pending
    return false

private def wasAvailable (target : TheoremVal) (premise : Name) : TacticM Bool := do
  if premise == target.name || premise.isInternal then return false
  if (target.type.find? (·.isConstOf premise)).isSome ||
      (target.value.find? (·.isConstOf premise)).isSome then
    return true
  let env ← getEnv
  let targetModule := env.getModuleIdxFor? target.name
  let premiseModule := env.getModuleIdxFor? premise
  if targetModule != premiseModule then
    let some idx := premiseModule | return false
    let imports := targetModule.map (fun idx => env.header.moduleData[idx]!.imports)
    return wasImported env (imports.getD env.header.imports) env.header.moduleNames[idx]!
  if let some targetRange ← findDeclarationRanges? target.name then
    if let some premiseRange ← findDeclarationRanges? premise then
      let stop := premiseRange.range.endPos
      let start := targetRange.range.pos
      return stop.line < start.line || (stop.line == start.line && stop.column < start.column)
  return false

elab "fixedPremiseType% " name:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo name)
  let levels ← Term.getLevelNames
  Term.setLevelNames (info.levelParams ++ levels.filter (!info.levelParams.contains ·))
  return info.type

/-- A held-out declaration cannot be used directly or through a later lemma. -/
def auditHeldOutProof (proof : Expr) (target : Name) : MetaM Unit := do
  let env ← getEnv
  let targetModule := env.getModuleIdxFor? target
  let roots := proof.getUsedConstants
  for name in roots do
    if name == ``sorryAx || (← collectAxioms name).contains ``sorryAx then
      throwError "held-out proof uses sorryAx via {name}"
  let mut seen : Std.HashSet Name := {}
  let mut pending := roots.toList
  while let name :: rest := pending do
    if name == target then throwError "held-out proof cites {target}"
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some idx := env.getModuleIdxFor? name then
      if targetModule.all (fun target => idx.toNat < target.toNat) then continue
    if let some info := env.find? name then
      pending := info.getUsedConstantsAsSet.toList ++ pending

private def usedLocals (expression : Expr) : MetaM (Array FVarId) := do
  return (collectFVars {} (← instantiateMVars expression)).fvarIds

private def localClosure (roots : Array FVarId) (expand : LocalDecl → Bool) :
    MetaM (Std.HashSet FVarId) := do
  let context ← getLCtx
  let mut seen : Std.HashSet FVarId := {}
  let mut pending := roots.toList
  while let id :: rest := pending do
    pending := rest
    if seen.contains id then continue
    seen := seen.insert id
    if let some decl := context.find? id then
      if expand decl then
        pending := (← usedLocals decl.type).toList ++ pending
        if let some value := decl.value? then
          pending := (← usedLocals value).toList ++ pending
  return seen

/-- Reject unselected proof hypotheses. Types and values of selected
premises, target dependencies, and referenced data can legitimately
mention proof parameters. -/
def auditLocalProof (proof target : Expr) (selected : Array FVarId) : MetaM Unit := do
  let used ← localClosure (← usedLocals proof) (·.isLet)
  let mut allowedRoots := selected ++ (← usedLocals target)
  let mut usedHypotheses := #[]
  for id in used.toArray do
    let some decl := (← getLCtx).find? id | continue
    if decl.binderInfo.isInstImplicit || !(← isProp decl.type) then
      allowedRoots := allowedRoots.push id
    else if !decl.isLet then
      usedHypotheses := usedHypotheses.push decl
  let allowed ← localClosure allowedRoots (fun _ => true)
  for hypothesis in usedHypotheses do
    unless allowed.contains hypothesis.fvarId do
      throwError "held-out proof uses unselected local hypothesis {hypothesis.userName}"

elab "fixed_premise_replay " target:ident "[" premises:ident,* "]" : tactic => do
  let original ← getMainGoal
  let targetType ← instantiateMVars (← original.getType)
  let (locals, goal) ← original.introNP (getIntrosSize targetType)
  replaceMainGoal [goal]
  let (reference, selected) ← withMainContext do
    let name ← realizeGlobalConstNoOverloadWithInfo target
    let .thmInfo info ← getConstInfo name | throwError "expected an existing theorem"
    let mut selected := #[]
    for premise in premises.getElems do
      match ← selectedHead premise with
      | .fvar id => selected := selected.push id
      | .const premiseName _ =>
        unless ← wasAvailable info premiseName do
          throwErrorAt premise "premise {premiseName} was not available at {name}"
      | _ => pure ()
    let parameters ← locals.filterM fun id => return !(← id.getDecl).isLet
    let head := mkConst name (info.levelParams.map Level.param)
    let proof := mkAppN head (parameters.map mkFVar)
    unless ← isDefEq (← inferType proof) (← getMainTarget) do
      throwError "the held-out goal differs from {name}"
    return (← instantiateMVars proof, selected)
  evaluate premises.getElems (pure reference)
  goal.withContext do
    auditLocalProof (← instantiateMVars (mkMVar goal)) (← goal.getType) selected
  auditHeldOutProof (← instantiateMVars (mkMVar original)) reference.getAppFn.constName!
  VampireHammer.timingLog "FIXED_PREMISE_PROOF_COMPLETE"

syntax (name := fixedPremiseProof) "fixedPremiseProof% " ident "[" ident,* "]" : term

@[term_elab fixedPremiseProof] def elabFixedPremiseProof : Term.TermElab := fun stx expectedType? => do
  let `(term| fixedPremiseProof% $target:ident [$premises,*]) := stx | throwUnsupportedSyntax
  -- With an exhausted heartbeat budget, Lean's recovery can hit another
  -- timeout while admitting the goal, before logging the actual tactic error.
  Term.withoutErrToSorry do
    let proof ← Term.elabTerm (← `(term| by fixed_premise_replay $target:ident [$premises,*])) expectedType?
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof

/-- Replay the type of an existing theorem with explicitly named premises
available when it was declared. Only diagnostic mode extracts instances from its body. -/
elab "fixed_premise_declaration " target:ident "[" premises:ident,* "]" : command => do
  Command.elabCommand (← `(command| example : fixedPremiseType% $target:ident :=
    @(fixedPremiseProof% $target:ident [$premises,*])))

end FixedPremiseEval
