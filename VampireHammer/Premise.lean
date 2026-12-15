import Lean
import VampireHammer.Lemma
import VampireHammer.Export.Inhabitation

/-!
# Premise collection

The base premises of a hammer call: the negated goal, explicit hint terms, the
local hypotheses (`*`), definitional equations of requested definitions
(`defeq`), and definitions unfolded throughout (`unfold`). The project's
premise enrichment (`Export.Internal.enrichFacts`) builds on this.

Compared with the former lean-auto collection:

* a hint is elaborated once and classified: a proposition becomes a premise,
  a `Nonempty α`/`Inhabited α` (possibly under binders) an inhabitant of `α`,
  and any other term a data hint. Data fields of a selected structure value
  can also supply inhabitants;
* a global theorem named by a hint is taken as the polymorphic constant itself,
  without elaborating implicit arguments;
* metavariables left by elaboration become universally quantified variables,
  and universe metavariables become level parameters with a reserved prefix
  (`_vampire_u`), which cannot clash with the declaration's own;
* duplicate hints are merged rather than rejected;
* every statement is normalized by reducible unfolding at each subterm and
  projections are written as projection functions, as lean-auto does, so that
  `a > b` and `b < a`, or `s.1` and `Prod.fst s`, become the same symbols.
-/

namespace VampireHammer.Premise

open Lean Meta Elab Tactic

inductive Origin where
  | negatedGoal
  | hypothesis (name : Name)
  /-- An explicit hint, with its source text. -/
  | hint (text : String)
  | specialized (label : String) (discovered : Bool)
  /-- Equation `index` of a definition requested with `defeq`. -/
  | equation (decl : Name) (index : Nat)
  deriving Inhabited, BEq

/-- A proposition with its proof. `levelParams` are universe parameters that
the premise may be instantiated at (the constant's own, or abstracted
universe metavariables). -/
structure Premise where
  proof : Expr
  statement : Expr
  levelParams : Array Name := #[]
  origin : Origin
  deriving Inhabited

/-- A non-proposition hint: a term `value : type`. For an inhabitant, `type`
is `∀ xs, α` and `value` the corresponding witness. -/
structure DataHint where
  value : Expr
  type : Expr
  levelParams : Array Name := #[]
  label : String
  deriving Inhabited

structure Collection where
  premises : Array Premise := #[]
  /-- Inhabitants from `Nonempty`/`Inhabited` evidence or selected structure values. -/
  inhabitants : Array DataHint := #[]
  /-- The inhabitants that come from explicit hints (also in `inhabitants`). -/
  hintInhabitants : Array DataHint := #[]
  /-- All other non-proposition hints. -/
  data : Array DataHint := #[]
  deriving Inhabited

/-- What the user asked for. -/
structure Request where
  terms : Array Term := #[]
  /-- Include every propositional hypothesis (`*`). -/
  localHypotheses : Bool := false
  unfold : Array Name := #[]
  defeq : Array Name := #[]
  /-- Skip hints that no longer elaborate. Set for goals derived from the
  original one, such as the case of an empty type, where simplification may
  have cleared a hypothesis that a hint names. -/
  lenient : Bool := false
  /-- Hypotheses introduced from the goal itself (its binders, by goal
  preparation). They belong to the goal, so they are premises even when the
  request lists its facts explicitly. -/
  goalBinders : Array FVarId := #[]

/-! ## Normalization -/

/-- Reducible unfolding at every subterm except class operations
(`isClassOperation`), and projections `s.i` as projection function
applications. Definitionally equal to the input. -/
def normalize (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  -- With opaque sets (`vampire.opaqueSets`), a set-valued term stays as
  -- written: `sᶜ` would otherwise unfold to the predicate `fun a => ¬ s a`.
  let opaqueSets := (← getOptions).getBool `vampire.opaqueSets
  let e ← withReducible <| transform e (pre := fun e => do
    let e := e.consumeMData
    if opaqueSets && (e.isApp || e.isConst) then
      if let some type ← (try some <$> inferType e catch _ => pure none) then
        if (← instantiateMVars type).isAppOf `Set then return .continue e
    -- A class abbreviation (`DecidableEq α`) stays folded: unfolded, it is a
    -- dependent function type whose instances are applied to arguments.
    if let .const name _ := e.getAppFn then
      if (← getReducibilityStatus name) == .reducible then
        if ← (try pure (← isClass? e).isSome catch _ => pure false) then
          if (← isType e) then return .done e
    -- A class operation at an instance (`@LT.lt ℕ instLTNat x y`) stays: the
    -- instances are reducible, but unfolded through them it no longer meets
    -- the same operation in a polymorphic fact (`@LT.lt α (toLT …)`). The IR
    -- relates the two through instance equations instead.
    if ← isClassOperation e then return .continue e
    return .continue (← whnfR e)) (usedLetOnly := false)
  transform e (pre := fun e => do
    let .proj structName index struct := e | return .continue
    let some field := (getStructureFields (← getEnv) structName)[index]? | return .continue
    try return .continue (← mkProjection struct field) catch _ => return .continue)

/-! ## Unfolding -/

/-- A definition to unfold: its value with its universe parameters. -/
structure Unfolding where
  name : Name
  value : Expr
  levelParams : List Name

private def unfoldingOf (name : Name) : MetaM Unfolding := do
  let some info := (← getEnv).find? name | throwError "vampire: unknown constant {name}"
  let some value := info.value? | throwError "vampire: {name} is not a definition and cannot be unfolded"
  return { name, value := ← normalize value, levelParams := info.levelParams }

/-- Order unfoldings so that no value mentions a later name; reject cycles. -/
private partial def orderUnfoldings (unfoldings : Array Unfolding) : MetaM (Array Unfolding) := do
  let names := unfoldings.map (·.name)
  let deps (u : Unfolding) := names.filter fun n => (u.value.find? (·.isConstOf n)).isSome
  let rec visit (u : Unfolding) (stack : List Name) (done : Array Unfolding) : MetaM (Array Unfolding) := do
    if done.any (·.name == u.name) then return done
    if stack.contains u.name then throwError "vampire: cyclic definitions requested for unfolding"
    let mut done := done
    for d in deps u do
      if let some dep := unfoldings.find? (·.name == d) then
        done ← visit dep (u.name :: stack) done
    return done.push u
  let mut done := #[]
  for u in unfoldings do done ← visit u [] done
  -- Dependencies come first; unfold dependents first so that their values'
  -- occurrences of later names are unfolded too.
  return done.reverse

/-- Replace each unfolded constant by its value and beta-reduce. -/
def unfold (unfoldings : Array Unfolding) (e : Expr) : MetaM Expr := do
  if unfoldings.isEmpty then return e
  let mut e := e
  for u in unfoldings do
    e := e.replace fun
      | .const n levels => if n == u.name then some (u.value.instantiateLevelParams u.levelParams levels) else none
      | _ => none
  Core.betaReduce e

/-! ## Hints -/

/-- `Nonempty α` or `Inhabited α`, possibly under binders, as a witness of `α`
under the same binders. -/
private def inhabitantOf? (proof type : Expr) : MetaM (Option (Expr × Expr)) :=
  forallTelescope type fun xs body => do
    let body ← whnfR body
    let witness? := match body.getAppFn, body.getAppArgs with
      | .const ``Nonempty [u], #[α] => some (α, mkApp2 (.const ``Classical.choice [u]) α (mkAppN proof xs))
      | .const ``Inhabited [u], #[α] => some (α, mkApp2 (.const ``Inhabited.default [u]) α (mkAppN proof xs))
      | _, _ => none
    let some (α, value) := witness? | return none
    return some (← mkLambdaFVars xs value, ← mkForallFVars xs α)

/-- A selected structure value can carry a witness even when no instance for
the witness type is registered. Project only fields of this actual value. -/
private def structureInhabitants (hint : DataHint) (budget : IO.Ref Nat) : MetaM (Array DataHint) := do
  if (← budget.get) == 0 || !hint.levelParams.isEmpty || hint.type.isForall || hint.type.isSort ||
      hint.value.hasMVar || hint.value.hasLooseBVars || hint.value.hasSorry then
    return #[]
  let allowance ← Export.SearchBudget.create 256
  let fields ← allowance.run do
    let type ← whnf hint.type
    (← Export.Internal.dataWitnessProjections hint.value type budget).filterMapM fun value => do
      let value ← instantiateMVars value
      let type ← instantiateMVars (← inferType value)
      if value.hasMVar || value.hasLooseBVars || type.hasMVar || type.hasLooseBVars ||
          type.isForall || type.isSort then
        return none
      return some { hint with value, type }
  return fields.getD #[]

/-- Universe parameters for a premise, renamed so that they cannot clash
with the declaration's own: a theorem stated over `u_1` would otherwise share
it with a goal over `Type*`, and monomorphization would treat it as fixed. -/
def freshLevelNames (params : List Name) : Array Name :=
  params.toArray.mapIdx fun i _ => Name.mkNum `_vampire_u i

/-- A constant's proof and statement over `freshLevelNames`. -/
def constantPremise (info : ConstantInfo) : Expr × Expr × Array Name :=
  let fresh := freshLevelNames info.levelParams
  let levels := fresh.toList.map Level.param
  (.const info.name levels, info.type.instantiateLevelParams info.levelParams levels, fresh)

/-- Elaborate a hint to a closed term with its type and abstracted universe
parameters. A global theorem is taken as its polymorphic constant. -/
def elabHint (term : Term) : TacticM (Expr × Expr × Array Name) := do
  if term.raw.isIdent && ((← getLCtx).findFromUserName? term.raw.getId).isNone then
    if let some name ← (try some <$> realizeGlobalConstNoOverloadWithInfo term catch _ => pure none) then
      let info ← getConstInfo name
      if ← isProp info.type then
        return constantPremise info
  Term.withoutModifyingElabMetaStateWithInfo <| withRef term <| Term.withoutErrToSorry do
    let e ← Term.elabTerm term none
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let result ← abstractMVars (← instantiateMVars e)
    -- Rename the abstracted universe parameters so that they cannot clash
    -- with the declaration's own.
    let fresh := freshLevelNames result.paramNames.toList
    let expr := result.expr.instantiateLevelParams result.paramNames.toList (fresh.toList.map .param)
    return (expr, ← inferType expr, fresh)

/-- The identifier at the head of a hint (`mem_top` of `mem_top g`), if any. -/
private def hintHead? (term : Term) : Option Name :=
  let stx := term.raw
  if stx.isIdent then some stx.getId
  else if stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent then some stx[0].getId
  else none

/-- Declarations named like the head of a hint that failed to elaborate, in
the namespaces of the constants that the goal and the local hypotheses
mention: `Subgroup.mem_top` for `mem_top g` under `open Filter`, where the
identifier resolved to `Filter.mem_top`. At most `limit`. -/
def hintSuggestions (term : Term) (goal : Expr) (limit : Nat := 3) : MetaM (Array Name) := do
  let some head := hintHead? term | return #[]
  let resolved ← try resolveGlobalConst (mkIdent head) catch _ => pure []
  let mut types := #[goal]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do types := types.push (← instantiateMVars decl.type)
  let mut namespaces : Array Name := #[]
  for type in types do
    for c in type.getUsedConstants do
      for n in [c, c.getPrefix] do
        unless n.isAnonymous || namespaces.contains n do namespaces := namespaces.push n
  let env ← getEnv
  let mut found := #[]
  for n in namespaces do
    if found.size ≥ limit then break
    let candidate := n ++ head
    if env.contains candidate && !resolved.contains candidate && !found.contains candidate &&
        !isPrivateName candidate then
      found := found.push candidate
  return found

/-! ## Collection -/

/-- Collect the base premises for a refutation, including `negatedGoal`.
The early direct check can request the original statements to match
the goal before reducible unfolding. Explicit unfoldings still apply. -/
def collect (request : Request) (negatedGoal : FVarId) (originalStatements := false) :
    TacticM Collection := do
  let unfoldings ← orderUnfoldings (← request.unfold.mapM fun name => unfoldingOf name)
  let prepare (e : Expr) : MetaM Expr := do
    if originalStatements && unfoldings.isEmpty then return ← instantiateMVars e
    unfold unfoldings (← normalize e)
  let mut collection : Collection := {}
  let mut seen : Array Expr := #[]
  -- The negated goal.
  let goalPremise : Premise :=
    { proof := .fvar negatedGoal, statement := ← prepare (← negatedGoal.getType), origin := .negatedGoal }
  collection := { collection with premises := collection.premises.push goalPremise }
  -- Local hypotheses.
  if request.localHypotheses then
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.fvarId == negatedGoal then continue
      let type ← instantiateMVars decl.type
      if ← isProp type then
        let premise : Premise :=
          { proof := decl.toExpr, statement := ← prepare type, origin := .hypothesis decl.userName }
        collection := { collection with premises := collection.premises.push premise }
      else if let some (value, α) ← inhabitantOf? decl.toExpr type then
        let inhabitant : DataHint := { value, type := α, label := decl.userName.toString }
        collection := { collection with inhabitants := collection.inhabitants.push inhabitant }
  -- The goal's own hypotheses.
  if !request.localHypotheses then
    let lctx ← getLCtx
    for id in request.goalBinders do
      let some decl := lctx.find? id | continue
      let type ← instantiateMVars decl.type
      if ← isProp type then
        let premise : Premise :=
          { proof := decl.toExpr, statement := ← prepare type, origin := .hypothesis decl.userName }
        collection := { collection with premises := collection.premises.push premise }
      else if let some (value, α) ← inhabitantOf? decl.toExpr type then
        let inhabitant : DataHint := { value, type := α, label := decl.userName.toString }
        collection := { collection with inhabitants := collection.inhabitants.push inhabitant }
  -- Explicit hints.
  let projections ← IO.mkRef 32
  for term in request.terms do
    let elaborated ← try some <$> elabHint term catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      if request.lenient then pure none else
      let suggestions ← try hintSuggestions term (← negatedGoal.getType) catch _ => pure #[]
      if suggestions.isEmpty then throw error
      let names := ", ".intercalate (suggestions.toList.map fun n => s!"`{n}`")
      throwErrorAt term "{error.toMessageData}\n\nvampire: the fact `{term}` did not elaborate; did you mean {names}?"
    let some (proof, type, levelParams) := elaborated | continue
    if seen.contains proof then continue
    seen := seen.push proof
    let text := toString term.raw.prettyPrint
    if ← isProp type then
      let premise : Premise := { proof, statement := ← prepare type, levelParams, origin := .hint text }
      collection := { collection with premises := collection.premises.push premise }
    else if let some (value, α) ← inhabitantOf? proof type then
      let inhabitant : DataHint := { value, type := α, levelParams, label := text }
      collection := { collection with
        inhabitants := collection.inhabitants.push inhabitant
        hintInhabitants := collection.hintInhabitants.push inhabitant }
    else
      let hint : DataHint := { value := proof, type, levelParams, label := text }
      let values ← structureInhabitants hint projections
      let values := values.filter fun value =>
        !collection.hintInhabitants.any (·.value == value.value)
      collection := { collection with
        data := collection.data.push hint
        inhabitants := collection.inhabitants ++ values
        hintInhabitants := collection.hintInhabitants ++ values }
  -- Definitional equations.
  for name in request.defeq do
    let equations ← match ← getEqnsFor? name with
      | some equations => pure equations
      | none => match ← getUnfoldEqnFor? name (nonRec := true) with
        | some equation => pure #[equation]
        | none => throwError "vampire: {name} has no definitional equations"
    for (equation, index) in equations.zipIdx do
      let (proof, type, levelParams) := constantPremise (← getConstInfo equation)
      let premise : Premise :=
        { proof, statement := ← prepare type, levelParams, origin := .equation name index }
      collection := { collection with premises := collection.premises.push premise }
  return collection

end VampireHammer.Premise
