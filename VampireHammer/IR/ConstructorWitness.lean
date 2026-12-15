import VampireHammer.Premise
import Lean.Meta.Tactic.Cases
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Tactic.Replace

/-! A selected existential equality can expose the constructor of a
particular local value. Eliminate the existential in Lean and rewrite the
goal, so the next export sees the constructor applications directly. -/

open Lean Meta Elab Tactic

register_option vampire.irConstructorWitness : Bool := {
  defValue := true
  descr := "Try rewriting the goal with a selected constructor witness. In only mode also expose related facts about witnesses of selected existential hypotheses"
}

namespace VampireHammer.IR.ConstructorWitness

private def existsBody? (expr : Expr) : Option (Expr × Expr) :=
  match expr.consumeMData with
  | .app (.app (.const ``Exists _) domain) body => some (domain, body)
  | _ => none

private partial def endsInExists (expr : Expr) : Bool :=
  match expr.consumeMData with
  | .forallE _ _ body _ => endsInExists body
  | body => (existsBody? body).isSome

private def plausibleHint (hint : Term) : TacticM Bool := do
  let stx := hint.raw
  let head := if stx.isIdent then stx else if stx.getKind == ``Lean.Parser.Term.app then stx[0] else stx
  unless head.isIdent do return true
  if let some decl := (← getLCtx).findFromUserName? head.getId then
    return endsInExists decl.type
  let env ← getEnv
  let names ← resolveGlobalName head.getId (enableLog := false)
  return names.any fun (name, _) => (env.find? name).any (endsInExists ·.type)

private partial def matchesConstructor (type : Expr) (locals : Array Expr)
    (witnesses : Array FVarId := #[]) : MetaM (Option Bool) := do
  if let some (domain, predicate) := existsBody? type then
    if witnesses.size >= 4 then return none
    return ← withLocalDeclD `w domain fun witness =>
      matchesConstructor (mkApp predicate witness).headBeta locals (witnesses.push witness.fvarId!)
  if witnesses.isEmpty then return none
  let some (_, lhs, rhs) := type.eq? | return none
  for (symm, rigid, constructor) in #[(false, lhs, rhs), (true, rhs, lhs)] do
    if rigid.hasAnyFVar witnesses.contains || !constructor.hasAnyFVar witnesses.contains then continue
    let head := (← whnf constructor).getAppFn
    let .const name _ := head | continue
    unless (← getEnv).isConstructor name do continue
    for candidate in locals do
      let saved ← saveState
      if ← isDefEq rigid candidate then
        return some symm
      saved.restore
  return none

private def specialize? (proof : Expr) (levels : Array Name) (locals : Array Expr) :
    MetaM (Option (Expr × Bool)) := withNewMCtxDepth do
  let substitutions ← levels.mapM fun _ => mkFreshLevelMVar
  let proof := proof.instantiateLevelParams levels.toList substitutions.toList
  let (args, _, body) ← forallMetaBoundedTelescope (← inferType proof) 12
  let some symm ← matchesConstructor body locals | return none
  let proof ← instantiateMVars (mkAppN proof args)
  if proof.hasMVar || proof.hasSorry then return none
  return some (proof, symm)

private partial def eliminate (goal : MVarId) (evidence : FVarId) (symm : Bool)
    (fuel : Nat := 4) : MetaM (Option MVarId) := goal.withContext do
  let type ← evidence.getType
  if (existsBody? type).isSome then
    if fuel == 0 then return none
    let #[branch] ← goal.cases evidence | return none
    let #[_, .fvar tail] := branch.fields | return none
    return ← eliminate branch.mvarId tail symm (fuel - 1)
  let target ← goal.getType
  let result ← goal.rewrite target (mkFVar evidence) symm
  unless result.mvarIds.isEmpty && result.eNew != target do return none
  let goal ← goal.replaceTargetEq result.eNew result.eqProof
  return some (← goal.clear evidence)

private def tryPremise (goal : MVarId) (proof : Expr) (levels : Array Name) (locals : Array Expr) :
    TacticM (Option MVarId) := do
  let saved ← saveState
  let result ← observing <| goal.withContext do
    let some (proof, symm) ← specialize? proof levels locals | return none
    let name ← mkFreshUserName `vampireConstructorWitness
    let noted ← goal.assert name (← inferType proof) proof
    let (evidence, inner) ← noted.intro1P
    eliminate inner evidence symm
  match result with
  | .ok (some rewritten) => return some rewritten
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | .ok none => pure ()
  saved.restore (restoreInfo := false)
  return none

/-- Try one checked constructor exposure. Ordinary named hints which cannot
end in an existential are never elaborated by this optional pass. -/
def rewrite? (goal : MVarId) (request : Premise.Request) : TacticM (Option MVarId) :=
  goal.withContext do
    let target ← goal.getType
    let lctx ← getLCtx
    let locals ← (collectFVars {} target).fvarIds.filterMapM fun id => do
      let some decl := lctx.find? id | return none
      if decl.isImplementationDetail || decl.type.isSort || (← isProp decl.type) then return none
      return some decl.toExpr
    if locals.isEmpty then return none
    let selected := if request.localHypotheses then lctx.getFVarIds else request.goalBinders
    let mut attempts := 0
    for id in selected do
      if attempts >= 8 then return none
      let some decl := lctx.find? id | continue
      if decl.isImplementationDetail || !endsInExists decl.type then continue
      attempts := attempts + 1
      if let some rewritten ← tryPremise goal decl.toExpr #[] locals then return some rewritten
    for hint in request.terms do
      if attempts >= 8 then break
      unless ← plausibleHint hint do continue
      attempts := attempts + 1
      let elaborated ← observing (Premise.elabHint hint)
      match elaborated with
      | .ok (proof, type, levels) =>
        if endsInExists type then
          if let some rewritten ← tryPremise goal proof levels locals then return some rewritten
      | .error error => if error.isInterrupt || error.isRuntime then throw error
    return none

end VampireHammer.IR.ConstructorWitness
