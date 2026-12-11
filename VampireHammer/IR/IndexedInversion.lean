import VampireHammer.IR.Datatypes
import Lean.Meta.Tactic.Cases

/-!
# Exhaustiveness at observed indexed types

Match constructor result types against an observed fiber. Use a Lean case
split over the actual fiber to certify that the matching constructors cover
it. A failure to certify a branch discards the entire proposed fact.
-/

namespace VampireHammer.IR.IndexedInversion

open Lean Meta

private structure Fiber where
  type : Expr
  info : InductiveVal
  levels : List Level
  params : Array Expr
  values : Array Expr := #[]

private def fiber? (type : Expr) : MetaM (Option Fiber) := do
  let .const name levels := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  if info.numIndices == 0 || info.ctors.length > 8 then return none
  let args := type.getAppArgs
  unless args.size == info.numParams + info.numIndices do return none
  if ← isProp type then return none
  return some {type, info, levels, params := args.extract 0 info.numParams}

private structure Branch where
  ctor : Name
  proposition : Expr
  build : Expr
  fields : Array Nat
  deriving Inhabited

private partial def branch? (fiber : Fiber) (x : Expr) (ctor : Name) : MetaM (Option Branch) := do
  let saved ← saveState
  try
    let constructor := mkAppN (mkConst ctor fiber.levels) fiber.params
    let (args, _, result) ← forallMetaTelescopeReducing (← inferType constructor)
    unless ← isDefEq result fiber.type do return none
    let args ← args.mapM instantiateMVars
    let rec abstractFields (i : Nat) (subst : Std.HashMap MVarId Expr)
        (locals : Array Expr) (fields : Array Nat) : MetaM (Option Branch) := do
      let replace (e : Expr) := e.replace fun
        | .mvar id => subst[id]?
        | _ => none
      if let some (.mvar id) := args[i]? then
        if !subst.contains id then
          let decl ← id.getDecl
          let type := replace (← instantiateMVars decl.type)
          if type.hasMVar then return none
          return ← withLocalDeclD decl.userName type fun field =>
            abstractFields (i + 1) (subst.insert id field) (locals.push field) (fields.push i)
      if i < args.size then return ← abstractFields (i + 1) subst locals fields
      let value := mkAppN constructor (args.map replace)
      if value.hasMVar then return none
      return some { ctor, fields
                    proposition := ← Datatypes.mkExistsFVars locals (← mkEq x value)
                    build := ← mkLambdaFVars locals value }
    abstractFields 0 {} #[] #[]
  finally
    saved.restore

private def proveExhaustive (x target : Expr) (branches : Array Branch)
    (proveBranch : Expr → List Expr → MetaM Expr := Datatypes.introWitnesses) : MetaM Expr := do
  let proof ← mkFreshExprMVar (some target) .syntheticOpaque
  for branch in ← proof.mvarId!.cases x.fvarId! do
    branch.mvarId.withContext do
      let some i := branches.findIdx? (fun b => some b.ctor == branch.ctorName) |
        throwError "could not certify pruning constructor {branch.ctorName}"
      let witnesses ← branches[i]!.fields.toList.mapM fun (j : Nat) =>
        match branch.fields[j]? with
        | some value => instantiateMVars value
        | none => throwError "missing constructor field {j}"
      let mut target ← branch.mvarId.getType
      let mut lefts := #[]
      for _ in [:i] do
        let .app (.app (.const ``Or _) left) right ← whnf target |
          throwError "expected a constructor disjunction"
        lefts := lefts.push (left, right)
        target := right
      let mut value ← if i + 1 < branches.size then
        let .app (.app (.const ``Or _) left) right ← whnf target |
          throwError "expected a constructor disjunction"
        pure <| mkApp3 (mkConst ``Or.inl) left right (← proveBranch left witnesses)
      else proveBranch target witnesses
      for (left, right) in lefts.reverse do value := mkApp3 (mkConst ``Or.inr) left right value
      branch.mvarId.assign value
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "incomplete constructor exhaustiveness proof"
  Meta.check proof
  return proof

private partial def constructorWitness? (build : Expr) (locals : Array Expr) :
    MetaM (Option Expr) := do
  let .forallE _ domain _ _ ← whnf (← inferType build) | return some build
  if ← isProp domain then return none
  let mut witness? := none
  for candidate in locals do
    if ← isDefEq (← inferType candidate) domain then
      witness? := some candidate
      break
  if witness?.isNone then
    witness? ← try
      let nonempty ← mkAppM ``Nonempty #[domain]
      if let some proof ← synthInstance? nonempty then
        some <$> mkAppM ``Classical.choice #[proof]
      else pure none
    catch ex => if ex.isInterrupt then throw ex else pure none
  let some witness := witness? | return none
  constructorWitness? (build.beta #[witness]) locals

private partial def constructorFromCase (build proof : Expr) (payloads : Array Expr := #[]) :
    MetaM (Expr × Array Expr) := do
  unless (← whnf (← inferType proof)).isAppOfArity ``Exists 2 do return (build, payloads)
  let value ← mkAppM ``Classical.choose #[proof]
  let rest ← mkAppM ``Classical.choose_spec #[proof]
  let payloads ← if ← isProof value then pure payloads else pure (payloads.push value)
  constructorFromCase (build.beta #[value]) rest payloads

private def deriveFiber (fiber : Fiber) (index : Nat) (locals : Array Expr) :
    MetaM (Option Source × Array Expr) := do
  withLocalDeclD `indexed_value fiber.type fun x => do
    let branches ← fiber.info.ctors.toArray.filterMapM (branch? fiber x)
    let target := if branches.isEmpty then mkConst ``False
      else Datatypes.rightOr (branches.map (·.proposition))
    let proof ← mkLambdaFVars #[x] (← proveExhaustive x target branches)
    -- Vampire sorts are inhabited. A certified empty fiber gives a
    -- contradiction only when Lean already has a term of that fiber.
    if branches.isEmpty && fiber.values.isEmpty then return (none, #[])
    let name := (fiber.info.name.str "indexed_exhaustive").appendIndexAfter index
    let proof := if branches.isEmpty then mkApp proof fiber.values[0]! else proof
    let statement ← inferType proof
    Meta.check proof
    let (witness?, payloads) ← if branches.size == 1 then
      let build := branches[0]!.build
      if let some value := fiber.values[0]? then
        let (witness, payloads) ← constructorFromCase build (mkApp proof value)
        pure (some witness, payloads)
      else
        pure (← constructorWitness? build locals, #[])
    else pure (none, #[])
    if let some witness := witness? then
      unless ← isDefEq (← inferType witness) fiber.type do
        throwError "constructor witness has an unexpected type"
      Meta.check witness
    for payload in payloads do Meta.check payload
    trace[vampire] "IR indexed inversion: {fiber.type}, {branches.map (·.ctor)}, witness={witness?.isSome}, payloads={payloads.size}"
    return (some {name, statement, proof? := some proof}, payloads ++ witness?.toArray)

private def provePackedBranch (target : Expr) (witnesses : List Expr) : MetaM Expr :=
  Datatypes.introExistsWitnesses target witnesses fun target => do
    let .app (.app (.const ``And _) indexEq) packedEq := target |
      throwError "expected index and packed equalities"
    let indexProof ← Datatypes.introWitnesses indexEq []
    let packedProof ← Datatypes.introWitnesses packedEq []
    return mkApp4 (mkConst ``And.intro) indexEq packedEq indexProof packedProof

/-- The general law compares fibers in the same `PSigma`. Specialize it
at the observed index without deleting any constructor branches. -/
private def derivePacked (fiber : Fiber) (id : Nat) : MetaM (Array Source) := do
  if fiber.info.numIndices != 1 || fiber.info.ctors.isEmpty then return #[]
  let familyHead := mkAppN fiber.type.getAppFn fiber.params
  let .forallE _ indexType _ _ ← whnf (← inferType familyHead) | return #[]
  withLocalDeclD `index indexType fun index =>
  withLocalDeclD `indexed_value (mkApp familyHead index) fun x => do
    let family ← mkLambdaFVars #[index] (mkApp familyHead index)
    let pack (tag value : Expr) :=
      mkAppOptM ``PSigma.mk #[none, some family, some tag, some value]
    let packed ← pack index x
    let branches ← fiber.info.ctors.toArray.mapM fun ctor => do
      let head := mkAppN (mkConst ctor fiber.levels) fiber.params
      forallTelescopeReducing (← inferType head) fun fields result => do
        let value := mkAppN head fields
        let tag := result.getAppArgs.back!
        let indexEq ← mkEq index tag
        let packedEq ← mkEq packed (← pack tag value)
        let proposition ← Datatypes.mkExistsFVars fields (mkApp2 (mkConst ``And) indexEq packedEq)
        return {ctor, proposition, build := value, fields := Array.range fields.size : Branch}
    let target := Datatypes.rightOr (branches.map (·.proposition))
    let universal ← mkLambdaFVars #[index, x] (← proveExhaustive x target branches provePackedBranch)
    let proof := universal.beta #[fiber.type.getAppArgs.back!]
    Meta.check proof
    trace[vampire] "IR indexed inversion: {fiber.type}, packed coverage for {branches.map (·.ctor)}"
    let name := (fiber.info.name.str "indexed_exhaustive").appendIndexAfter id
    -- In the observed-value case, the ground instances keep the explicit
    -- equalities visible to the IR after guarded-carrier translation.
    let proofs := if fiber.values.isEmpty then #[proof] else fiber.values.map (mkApp proof)
    proofs.mapIdxM fun i proof => do
      let statement ← inferType proof
      return {name := name.appendIndexAfter i, statement, proof? := some proof}

private def addFiber (fibers : Array Fiber) (type : Expr) (value? : Option Expr := none) :
    MetaM (Array Fiber) := do
  if type.hasLooseBVars || type.hasMVar then return fibers
  if let some i := fibers.findIdx? (·.type == type) then
    let some value := value? | return fibers
    return fibers.modify i fun f =>
      if f.values.size >= 4 || f.values.contains value then f
      else {f with values := f.values.push value}
  let some fiber ← fiber? type | return fibers
  return fibers.push {fiber with values := value?.toArray}

/-- Avoid type inference on source subterms whose head cannot return a
directly named indexed family. -/
private def hasIndexedCodomain (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let type? ← match e.getAppFn with
    | .const name _ => pure ((env.find? name).map (·.type))
    | .fvar id => pure (((← getLCtx).find? id).map (·.type))
    | _ => pure none
  let some type := type? | return false
  let .const name _ := type.getForallBody.getAppFn | return false
  let some (.inductInfo info) := env.find? name | return false
  return info.numIndices > 0

private def observedFibers (sources : Array Source) (limit : Nat) :
    MetaM (Array Fiber × Array Expr) := do
  let mut fibers := #[]
  let mut locals := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail || (← isProp decl.type) do
      locals := locals.push decl.toExpr
      if fibers.size < limit then
        fibers ← addFiber fibers (← instantiateMVars decl.type) (some decl.toExpr)
  let mut remaining := 4096
  let mut seen : Std.HashSet Expr := {}
  let mut todo := (sources.filter (·.role == .negatedConjecture)).toList.map (·.statement) ++
    (sources.filter (·.role != .negatedConjecture)).toList.map (·.statement)
  while fibers.size < limit && remaining > 0 do
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    remaining := remaining - 1
    fibers ← addFiber fibers e
    if fibers.size < limit && !e.hasLooseBVars && !e.hasMVar && (← hasIndexedCodomain e) then
      let type? ← try some <$> inferType e
        catch ex => if ex.isInterrupt then throw ex else pure none
      if let some type := type? then fibers ← addFiber fibers type (some e)
    todo := match e with
      | .app .. => e.getAppFn :: e.getAppArgs.toList ++ todo
      | .lam _ d b _ | .forallE _ d b _ => d :: b :: todo
      | .letE _ t v b _ => t :: v :: b :: todo
      | .mdata _ e | .proj _ _ e => e :: todo
      | _ => todo
  return (fibers, locals)

/-- Case facts and constructor values certified in Lean before they reach the IR. -/
def derive (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source × Array Expr) := do
  unless vampire.irIndexedInversion.get (← getOptions) do return (#[], #[])
  let (fibers, locals) ← observedFibers sources limit
  let mut facts := #[]
  let mut witnesses := #[]
  for (fiber, i) in fibers.zipIdx do
    let saved ← saveState
    try
      let start ← IO.getNumHeartbeats
      let (newFacts, values) ← withTheReader Core.Context (fun ctx =>
        let remaining := if ctx.maxHeartbeats == 0 then 2000000
          else max 1 (ctx.maxHeartbeats - (start - ctx.initHeartbeats))
        {ctx with initHeartbeats := start, maxHeartbeats := min 2000000 remaining}) do
          try
            let (fact?, values) ← deriveFiber fiber i locals
            return (fact?.toArray, values)
          catch ex =>
            saved.restore
            if ex.isInterrupt then throw ex
            let packed ← derivePacked fiber i
            if packed.isEmpty then
              trace[vampire] "IR indexed inversion skipped {fiber.type}: {ex.toMessageData}"
            return (packed, #[])
      facts := facts ++ newFacts
      witnesses := witnesses ++ values
    catch ex =>
      saved.restore
      if ex.isInterrupt then throw ex
      trace[vampire] "IR indexed inversion skipped {fiber.type}: {ex.toMessageData}"
  return (facts, witnesses)

end VampireHammer.IR.IndexedInversion
