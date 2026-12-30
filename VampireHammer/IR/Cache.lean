import Lean
import Std.Sync.Mutex
import VampireHammer.Options
import VampireHammer.IR.DiskCache

/-!
# Proof cache of `vampire`

The bounded memory cache and the project-local disk cache store completed
Lean proofs. The key closes the goal over its local context and includes the
request, universes, name resolution context, and tactic options. A disk hit
is checked by the kernel against the complete closed goal in the current
environment before the proof is applied to the current locals.
-/

namespace VampireHammer.IR.Cache

open Lean Meta Elab Tactic

private structure Key where
  -- Local hints resolve by name, so alpha-equivalence is too coarse.
  goal : ExprStructEq
  levels : List Name
  request : String
  namespaceName : Name
  openDecls : List OpenDecl
  options : Array (Name × DataValue)
  deriving BEq

private structure Entry where
  key : Key
  proof : Expr

private initialize entries : Std.Mutex (Array Entry) ← Std.Mutex.new #[]

/-- At most this many proofs are kept; the oldest is dropped first. -/
def capacity : Nat := 64

/-- Remove every cached proof from the current process's memory. -/
def clear : IO Unit := entries.atomically (set (#[] : Array Entry))

private def isCacheOption (name : Name) : Bool :=
  name == `vampire.cache || name == `vampire.diskCache || name == `vampire.cacheDir

/-- The `vampire` options that differ from their defaults, except the cache's
own options. -/
private def relevantOptions : CoreM (Array (Name × DataValue)) := do
  let mut result := #[]
  for (name, value) in ← getOptions do
    unless (`vampire).isPrefixOf name do continue
    if isCacheOption name then continue
    let declaration? ← try some <$> getOptionDecl name catch _ => pure none
    if let some declaration := declaration? then
      if declaration.defValue == value then continue
    result := result.push (name, value)
  return result.qsort (·.1.toString < ·.1.toString)

/-- The cache key of the main goal and the locals it is closed over; `none`
if the goal has metavariables. -/
private def keyOf (request : String) : TacticM (Option (Key × Array Expr)) := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    -- Not the declaration's own auxiliary local (its recursive reference),
    -- whose name differs between otherwise identical theorems.
    let locals := (← getLCtx).foldl (init := #[]) fun acc decl =>
      if decl.isImplementationDetail then acc else acc.push decl.toExpr
    let closed ← instantiateMVars (← mkForallFVars locals target (usedLetOnly := false))
    if closed.hasMVar || closed.hasFVar then return none
    return some ({ goal := ⟨closed⟩, levels := ← Term.getLevelNames, request
                   namespaceName := ← getCurrNamespace, openDecls := ← getOpenDecls
                   options := ← relevantOptions }, locals)

private def diskKey (key : Key) : TacticM (Option String) := do
  let some goal := DiskCache.exprKey? key.goal.val | return none
  let env ← getEnv
  let defaults := (← getOptionDecls).toArray.filterMap fun (name, declaration) =>
    if (`vampire).isPrefixOf name && !isCacheOption name then
      some (name, declaration.defValue)
    else none
  let opens := key.openDecls.map fun
    | .simple ns except => (false, ns, except)
    | .explicit id decl => (true, id, [decl])
  return some (reprStr (Lean.githash, Lean.versionString, env.header.mainModule, env.header.imports,
    env.isExporting, goal, key.levels, key.request, key.namespaceName, opens,
    defaults.qsort (·.1.toString < ·.1.toString), key.options))

private partial def lakeRoot? (dir : System.FilePath) : IO (Option System.FilePath) := do
  if (← (dir / "lakefile.lean").pathExists) || (← (dir / "lakefile.toml").pathExists) then
    return some dir
  let some parent := dir.parent | return none
  lakeRoot? parent

private def diskLocation (key : Key) : TacticM (Option (System.FilePath × String)) := do
  let options ← getOptions
  unless vampire.diskCache.get options do return none
  let override := vampire.cacheDir.get options
  let file ← getFileName
  let dir ← try
    let cwd ← IO.currentDir
    if !override.isEmpty then
      let path : System.FilePath := ⟨override⟩
      pure (if path.isAbsolute then path else cwd / path)
    else
      let source : System.FilePath := ⟨file⟩
      let source := if source.isAbsolute then source else cwd / source
      let root ← match source.parent with
        | some parent => lakeRoot? parent
        | none => pure none
      let root ← if root.isSome then pure root else lakeRoot? cwd
      pure ((root.getD cwd) / ".lake" / "vampire-proof-cache")
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return none
  return (← diskKey key).map (dir, ·)

private def remember (key : Key) (proof : Expr) : IO Unit :=
  entries.atomically <| modify fun es =>
    let es := es.filter (!·.key == key)
    let es := if es.size ≥ capacity then es.extract 1 es.size else es
    es.push { key, proof }

private def closedProof (proof : Expr) : Bool :=
  !proof.hasMVar && !proof.hasSorry && !proof.hasFVar && !proof.hasLooseBVars

private def checkDiskProof (env : Environment) (key : Key) (proof : Expr) : Bool :=
  closedProof proof && match Kernel.check env {} proof with
  | .ok actualType => Kernel.isDefEqGuarded env {} actualType key.goal.val
  | .error _ => false

private abbrev Expansion := StateT (Std.HashMap ExprStructEq (Option Expr)) (Except String)

/-- Replace constants produced during this tactic call with their checked bodies.
Memoization by expression preserves sharing and distinguishes universe instances. -/
private partial def expandTransient (before after : Environment) (expr : Expr) : Expansion Expr := do
  let key : ExprStructEq := ⟨expr⟩
  if let some result := (← get)[key]? then
    let some value := result | throw s!"cyclic auxiliary proof at {expr}"
    return value
  unless (← get).size < 262144 do throw "auxiliary expansion exceeded its expression limit"
  modify (·.insert key none)
  let visit := expandTransient before after
  let value ← match expr with
    | .const name levels =>
      if before.containsOnBranch name then pure expr else do
        let some info := after.find? name | throw s!"auxiliary {name} is unavailable"
        let value ← match info with
          | .thmInfo theoremInfo => pure theoremInfo.value
          | .defnInfo defnInfo =>
            if info.isUnsafe then throw s!"auxiliary {name} is unsafe" else pure defnInfo.value
          | _ => throw s!"auxiliary {name} has no supported body"
        unless info.levelParams.length == levels.length do
          throw s!"auxiliary {name} has mismatched universes"
        visit (value.instantiateLevelParams info.levelParams levels)
    | .app fn arg => pure (expr.updateApp! (← visit fn) (← visit arg))
    | .lam _ domain body _ => pure (expr.updateLambdaE! (← visit domain) (← visit body))
    | .forallE _ domain body _ => pure (expr.updateForallE! (← visit domain) (← visit body))
    | .letE _ type value body _ => pure (expr.updateLetE! (← visit type) (← visit value) (← visit body))
    | .mdata _ body => pure (expr.updateMData! (← visit body))
    | .proj _ _ body => pure (expr.updateProj! (← visit body))
    | _ => pure expr
  modify (·.insert key (some value))
  return value

private def portableProof (before after : Environment) (proof : Expr) : Except String Expr := do
  if proof.getUsedConstants.all before.containsOnBranch then return proof
  let (value, _) ← (expandTransient before after proof).run {}
  return value

private def applyProof (entry : Expr) (locals : Array Expr) : TacticM Bool := do
  let goal ← getMainGoal
  goal.withContext do
    -- Let declarations bind their stored values in the cached expression.
    let args ← locals.filterM fun fvar => return !(← fvar.fvarId!.isLetVar)
    let proof := entry.betaRev args.reverse (useZeta := true)
    let saved ← saveState
    let ok ← try
        Meta.check proof
        isDefEq (← inferType proof) (← goal.getType)
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure false
    unless ok do
      saved.restore
      return false
    goal.assign proof
    replaceMainGoal []
    return true

private def lookupMemory (key : Key) (locals : Array Expr) : TacticM Bool := do
  let some entry := (← entries.atomically get).find? (·.key == key) | return false
  if ← applyProof entry.proof locals then
    trace[vampire] "vampire: cached proof"
    return true
  entries.atomically (modify fun es => es.filter (!·.key == key))
  return false

private def lookupDisk (key : Key) (locals : Array Expr)
    (location : Option (System.FilePath × String)) : TacticM Bool := do
  let some (dir, fullKey) := location | return false
  let some proof ← DiskCache.read? dir fullKey | return false
  unless checkDiskProof (← getEnv) key proof do return false
  unless ← applyProof proof locals do return false
  remember key proof
  trace[vampire] "vampire: cached proof (disk)"
  return true

/-- Close the main goal with a cached proof, if there is one that checks. -/
def lookup? (request : String) : TacticM Bool := do
  unless vampire.cache.get (← getOptions) do return false
  let some (key, locals) ← keyOf request | return false
  if ← lookupMemory key locals then return true
  lookupDisk key locals (← diskLocation key)

/-- Run `k`, which closes the main goal, and store its proof. -/
def withCache (request : String) (k : TacticM Unit) : TacticM Unit := do
  unless vampire.cache.get (← getOptions) do return ← k
  let some (key, locals) ← keyOf request | return ← k
  if ← lookupMemory key locals then return
  let location ← diskLocation key
  if ← lookupDisk key locals location then return
  let before ← getEnv
  let goal ← getMainGoal
  k
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasMVar || proof.hasSorry then
    trace[vampire] "vampire: proof not cached (metavariables or sorry): {proof.hasMVar} {proof.hasSorry}"
    return
  let closed ← goal.withContext do
    -- Closing imports local types and let values that can still contain assigned metavariables.
    instantiateMVars (← mkLambdaFVars locals proof)
  unless closedProof closed do return
  remember key closed
  if let some (dir, fullKey) := location then
    match portableProof before (← getEnv) closed with
    | .error error => trace[vampire] "vampire: proof not saved to disk ({error})"
    | .ok portable =>
      if checkDiskProof before key portable then
        DiskCache.write dir fullKey portable
      else
        trace[vampire] "vampire: proof not saved to disk (kernel check in original environment failed)"

end VampireHammer.IR.Cache
