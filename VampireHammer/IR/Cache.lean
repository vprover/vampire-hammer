import Lean
import Std.Sync.Mutex
import VampireHammer.Options

/-!
# Proof cache of `vampire`

A bounded, process-local store of completed proofs, so that re-elaborating an
unchanged call (for example after an edit elsewhere in the file) does not run
Vampire again. Nothing of the search is stored, only the final Lean proof.

The key is the goal closed over its whole local context, the declaration's
universe parameters, the request and its resolved names, the name resolution context, and
the `vampire` options that differ from their defaults. The proof is stored
abstracted over the locals and applied to them again on a hit. The result is
type-checked against the current goal. A proof that fails this check is dropped.
-/

namespace VampireHammer.IR.Cache

open Lean Meta Elab Tactic

private structure Key where
  goal : Expr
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

/-- Remove every cached proof. -/
def clear : IO Unit := entries.atomically (set (#[] : Array Entry))

/-- The `vampire` options that differ from their defaults, except the cache's
own switch. -/
private def relevantOptions : CoreM (Array (Name × DataValue)) := do
  let mut result := #[]
  for (name, value) in ← getOptions do
    unless (`vampire).isPrefixOf name do continue
    if name == `vampire.cache then continue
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
    return some ({ goal := closed, levels := ← Term.getLevelNames, request
                   namespaceName := ← getCurrNamespace, openDecls := ← getOpenDecls
                   options := ← relevantOptions }, locals)

/-- Close the main goal with a cached proof, if there is one that checks. -/
def lookup? (request : String) : TacticM Bool := do
  unless vampire.cache.get (← getOptions) do return false
  let some (key, locals) ← keyOf request | return false
  let found := (← entries.atomically get).find? (·.key == key)
  let some entry := found | return false
  let goal ← getMainGoal
  goal.withContext do
    -- Let declarations bind their stored values in the cached expression.
    let args ← locals.filterM fun fvar => return !(← fvar.fvarId!.isLetVar)
    let proof := entry.proof.betaRev args.reverse (useZeta := true)
    let saved ← saveState
    let ok ← try
        Meta.check proof
        isDefEq (← inferType proof) (← goal.getType)
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure false
    unless ok do
      saved.restore
      entries.atomically (modify fun es => es.filter (!·.key == key))
      return false
    trace[vampire] "vampire: cached proof"
    goal.assign proof
    replaceMainGoal []
    return true

/-- Run `k`, which closes the main goal, and store its proof. -/
def withCache (request : String) (k : TacticM Unit) : TacticM Unit := do
  if ← lookup? request then return
  let enabled := vampire.cache.get (← getOptions)
  let key? ← if enabled then keyOf request else pure none
  let goal ← getMainGoal
  k
  let some (key, locals) := key? | return
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasMVar || proof.hasSorry then
    trace[vampire] "vampire: proof not cached (metavariables or sorry): {proof.hasMVar} {proof.hasSorry}"
    return
  let closed ← goal.withContext (mkLambdaFVars locals proof)
  if closed.hasFVar then return
  entries.atomically <| modify fun es =>
    let es := es.filter (!·.key == key)
    let es := if es.size ≥ capacity then es.extract 1 es.size else es
    es.push { key, proof := closed }

end VampireHammer.IR.Cache
