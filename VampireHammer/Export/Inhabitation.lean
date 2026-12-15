import VampireHammer.Lemma
import VampireHammer.Options
import VampireHammer.Replay.Diagnostics
import VampireHammer.Export.SearchBudget

/-! Recover domain witnesses already implied by the source signature.
Every recovered witness is an ordinary Lean term. -/

namespace VampireHammer.Export.Internal

open Lean Meta

/-- Reject different rigid result heads before expensive unification. Aliases,
lets and metavariables retain the normal matching path. This also prevents
irrelevant functions from consuming the bounded application-attempt count. -/
private def rigidHead? (type : Expr) : MetaM (Option Name) := do
  match type.getAppFn with
  | .const name _ =>
    return if (← getEnv).find? name |>.any (·.isInductive) then some name else none
  | .fvar id =>
    let decl ← id.getDecl
    return if decl.isLet then none else some id.name
  | _ => return none

private def incompatibleResult (candidateType target : Expr) : MetaM Bool := do
  let mut result := candidateType
  while result.isForall do result := result.bindingBody!
  let some left ← rigidHead? result | return false
  let some right ← rigidHead? target | return false
  return left != right

/-- Recover a value using existing locals, including functions omitted from
the exported formulas. Applications and constructor witnesses share bounds on
depth, arity and candidate attempts. Failed matches restore all metavariable state. -/
partial def localDomainWitness (type : Expr) (candidates : Array Expr)
    (budget : IO.Ref Nat) (depth : Nat) : MetaM (Option Expr) := do
  let onlyFacts := vampire.onlyFacts.get (← getOptions)
  unless onlyFacts do
    if let some witness ← trySynthInhabited type then return some witness
  -- Inhabited itself can be a first-order domain (e.g. a hypothesis
  -- Inhabited α → P). A real Nonempty α justifies constructing its dictionary;
  -- a binder from a quantified premise must never stand in for that value.
  if !onlyFacts && type.isAppOfArity ``Inhabited 1 then
    let domain := type.getAppArgs[0]!
    let nonempty ← mkAppM ``Nonempty #[domain]
    if let .some proof ← trySynthInstance nonempty then
      return some (← mkAppM ``Classical.inhabited_of_nonempty #[proof])
  for candidate in candidates do
    let saved ← saveState
    if ← isDefEq (← inferType candidate) type then
      return some (← instantiateMVars candidate)
    saved.restore
  if depth == 0 then return none
  -- The carrier of a quotient need not occur as a rendered sort. For
  -- example, a vertex v already witnesses Quot (Sym2.Rel V) via the pair
  -- (v, v). Expose these constructors only at their actual result types
  -- and let the same bounded search supply every argument.
  let functions := match type.getAppFn, type.getAppArgs with
    | .const ``Quot levels, #[α, r] => #[mkApp2 (mkConst ``Quot.mk levels) α r] ++ candidates
    | .const ``Prod levels, #[α, β] => #[mkApp2 (mkConst ``Prod.mk levels) α β] ++ candidates
    | _, _ => candidates
  for candidate in functions do
    let candidateType ← whnf (← inferType candidate)
    unless candidateType.isForall do continue
    if ← incompatibleResult candidateType type then continue
    if (← budget.get) == 0 then return none
    budget.modify (· - 1)
    let saved ← saveState
    let (args, _, result) ← forallMetaTelescopeReducing candidateType
    let mut usable := args.size <= 8 && (← isDefEq result type)
    if usable then
      for arg in args do
        let value ← instantiateMVars arg
        unless value.isMVar do continue
        let domain ← instantiateMVars (← inferType value)
        -- Do not search for types or invent polymorphic specializations.
        if domain.isSort then
          usable := false
          break
        let some witness ← localDomainWitness domain candidates budget (depth - 1) | do
          usable := false
          break
        value.mvarId!.assign witness
    if usable then
      let witness ← instantiateMVars (mkAppN candidate args)
      if !witness.hasExprMVar && !witness.hasLevelMVar then return some witness
    saved.restore
  return none

/-- Witness functions that a proof `proof` provides through unfolding: for
`proof : ∀ x̄, P x̄` with `P x̄` unfolding to `Nonempty τ` or `∃ y : τ, _`, the
function `fun x̄ => choice (proof x̄) : ∀ x̄, τ`; conjunctions and fields of
proposition-valued structures are followed (`h : G.Connected` gives
`fun u v => Classical.choice (h.preconnected u v) : ∀ u v, G.Walk u v`, as
`G.Reachable u v` is `Nonempty (G.Walk u v)`). At most `limit` results. -/
partial def unfoldedWitnesses (proof : Expr) (depth : Nat := 2) (limit : Nat := 16) :
    MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec go (proof : Expr) (depth : Nat) : MetaM Unit := do
    if (← found.get).size ≥ limit then return
    let type ← instantiateMVars (← inferType proof)
    forallTelescopeReducing type fun xs body => do
      if xs.size > 4 then return
      let body ← whnfD body
      let applied ← mkExpectedTypeHint (mkAppN proof xs) body
      match body.getAppFn, body.getAppArgs with
      | .const ``Nonempty [u], #[α] =>
        found.modify (·.push (← mkLambdaFVars xs (mkApp2 (.const ``Classical.choice [u]) α applied)))
      | .const ``Exists _, _ =>
        found.modify (·.push (← mkLambdaFVars xs (← mkAppM ``Classical.choose #[applied])))
      | .const ``And _, _ =>
        if depth > 0 then
          for part in [``And.left, ``And.right] do
            go (← mkLambdaFVars xs (← mkAppM part #[applied])) (depth - 1)
      | .const name _, _ =>
        if depth == 0 then return
        let env ← getEnv
        unless (getStructureInfo? env name).isSome do return
        for field in getStructureFieldsFlattened env name false do
          let saved ← saveState
          try
            let value ← mkProjection applied field
            if ← isProp (← inferType value) then
              go (← mkLambdaFVars xs value) (depth - 1)
          catch error =>
            saved.restore
            if error.isInterrupt || error.isRuntime then throw error
      | _, _ => pure ()
  try go proof depth catch error => if error.isInterrupt || error.isRuntime then throw error
  found.get

private def declaredNonemptyValue? (decl : LocalDecl) : MetaM (Option Expr) := do
  unless decl.binderInfo.isInstImplicit do return none
  let type ← whnf decl.type
  let (.const ``Nonempty [u], #[domain]) := (type.getAppFn, type.getAppArgs) | return none
  if ← isProp domain then return none
  return some (mkApp2 (.const ``Classical.choice [u]) domain decl.toExpr)

/-- Keep data and the proof dependencies of data, the goal and selected
premises. Other proof locals are excluded from replay in `only` mode. -/
def onlyExcludedProofs (roots : Array Expr) (keepNonemptyInstances : Bool := false) :
    MetaM (Array FVarId) := do
  unless vampire.onlyFacts.get (← getOptions) do return #[]
  let lctx ← getLCtx
  let mut needed := roots.foldl collectFVars {}
  let mut excluded := #[]
  -- Local declarations and let values refer only to earlier locals.
  for id in lctx.getFVarIds.reverse do
    let decl := lctx.get! id
    if needed.fvarIds.contains id || !(← isProp decl.type) ||
        (keepNonemptyInstances && (← declaredNonemptyValue? decl).isSome) then
      needed := collectFVars needed decl.type
      if let some value := decl.value? then needed := collectFVars needed value
    else
      excluded := excluded.push id
  return excluded

/-- Data fields of an actual structure or class value. Only callers with
access to `value` may use these projections as witness candidates. -/
def dataWitnessProjections (value type : Expr) (budget : IO.Ref Nat) : MetaM (Array Expr) := do
  if (← budget.get) == 0 then return #[]
  let .const name _ := type.getAppFn | return #[]
  let env ← getEnv
  unless (getStructureInfo? env name).isSome do return #[]
  let mut fields := #[]
  for field in getStructureFieldsFlattened env name true do
    if (← budget.get) == 0 then break
    budget.modify (· - 1)
    let saved ← saveState
    try
      let projected ← mkProjection value field
      unless ← isProp (← inferType projected) do fields := fields.push projected
    catch error =>
      saved.restore
      if error.isInterrupt || error.isRuntime then throw error
  return fields

/-- Values that local declarations make available, as candidates for domain
witnesses: the locals themselves, `Classical.choose` of local existentials,
the values of local `Nonempty`/`Inhabited` instances, and the data fields of
local structure values. In `only` mode, a declared `Nonempty` instance contributes its data witness.
Both routes use these candidates. -/
def localWitnessCandidates : MetaM (Array Expr) := do
  let mut localWitnesses := #[]
  let projections ← IO.mkRef 64
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      -- Unselected proof hypotheses must not supply hidden existential or
      -- Nonempty witnesses in `only` mode. Selected witnesses are already
      -- registered in the reification state.
      if vampire.onlyFacts.get (← getOptions) && (← isProp decl.type) then
        if let some value ← declaredNonemptyValue? decl then
          localWitnesses := localWitnesses.push value
        continue
      localWitnesses := localWitnesses.push (mkFVar decl.fvarId)
      let type ← whnf decl.type
      if type.isAppOf ``Exists then
        let witness ← mkAppM ``Classical.choose #[mkFVar decl.fvarId]
        localWitnesses := localWitnesses.push witness
      -- Propositions that give witnesses only after unfolding, under
      -- binders or inside structures (`G.Connected`).
      if ← isProp decl.type then
        if !type.isAppOf ``Exists && !type.isAppOf ``Nonempty then
          localWitnesses := localWitnesses ++ (← unfoldedWitnesses (mkFVar decl.fvarId))
      match type.getAppFn, type.getAppArgs with
      | .const ``Nonempty [u], #[α] =>
        localWitnesses := localWitnesses.push
          (mkApp2 (.const ``Classical.choice [u]) α (mkFVar decl.fvarId))
      | .const ``Inhabited [u], #[α] =>
        localWitnesses := localWitnesses.push
          (mkApp2 (.const ``Inhabited.default [u]) α (mkFVar decl.fvarId))
      | _, _ => pure ()
      -- Records and classes can carry values/functions without exporting
      -- them as logical facts. Project their data fields from the actual
      -- local value, using metadata rather than mathematical names.
      unless ← isProp type do
        localWitnesses := localWitnesses ++ (← dataWitnessProjections decl.toExpr type projections)
  return localWitnesses

end VampireHammer.Export.Internal
