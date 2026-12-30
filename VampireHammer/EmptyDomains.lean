import VampireHammer.UnfoldingPlan
import VampireHammer.Export.Inhabitation
import VampireHammer.Replay.Diagnostics
import VampireHammer.Export.Diagnostics

/-! Witnesses for possibly empty types, searched only when a proof needs one.

The prover's sorts are nonempty, so a problem that quantifies over a type
variable `α` without an inhabitant cannot be exported (`IsSMulRegular (ULift R)
r ↔ IsSMulRegular R r` holds for empty `R` too). Rather than searching for an
inhabitant before the proof search starts, the goal is proved under the
assumption `h : Nonempty α` (with an `Inhabited α` instance, so that `α` and
types built from it such as `ULift α` have witnesses):

1. if the proof does not use `h`, it proves the goal as it is;
2. otherwise the goal is split on `Nonempty α`. In the empty case a type `T`
   with a projection to `α` (`α` itself, `ULift α`, `{x // p x}`, `α × β`) has
   no elements: after opening proposition-valued definitions, `∀ x : T, P x`
   is rewritten to `True` and `∃ x : T, P x` to `False` by checked equations,
   every term of a function type out of `α` (a local, or a closed term of the
   goal and hypotheses such as `f ⁻¹' s` or `g ∘ f`) to one canonical
   function (the designated `∅` when available), outermost terms first, and
   `simp` simplifies the rest. Anything left goes back to the hammer without the `IsEmpty`
   instances and, once unused, the assumption `¬ Nonempty α`: the prover's
   sorts are nonempty, so a fact stating the emptiness (`∀ x : α, False`)
   would refute any problem by a proof that cannot be replayed. -/

namespace VampireHammer.EmptyDomains

open Lean Meta

/-- Local type variables for which the cheap witness recovery finds nothing:
no local of the type, no `Nonempty` instance, and no short application of local
functions (`f a` for `f : α → β`). -/
def candidates : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let locals := lctx.foldl (init := #[]) fun locals decl =>
    if decl.isImplementationDetail then locals else locals.push decl.toExpr
  let mut found := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let .sort level ← whnf decl.type | continue
    if level.isZero then continue
    let type := decl.toExpr
    if let .some _ ← trySynthInstance (mkApp (.const ``Nonempty [level]) type) then continue
    let saved ← saveState
    let witness? ← Export.Internal.localDomainWitness type locals (← IO.mkRef 64) 3
    saved.restore
    if witness?.isSome then continue
    found := found.push type
  return found

/-- `x ↦ e x : T → type`, for `T` the type itself, a structure with a field
of that type (`ULift`, `Subtype`, `Prod`), or the domain of a local function
into such a type (if `type` is empty, so is the domain of `f : α → type`). -/
private partial def projection? (domain type : Expr) (depth : Nat := 3) : MetaM (Option Expr) := do
  if ← isDefEq domain type then
    return some (← withLocalDeclD `x domain fun x => mkLambdaFVars #[x] x)
  if depth == 0 then return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let .forallE _ argument result _ ← whnf (← instantiateMVars decl.type) | continue
    if result.hasLooseBVars || (← isProp result) then continue
    unless ← isDefEq argument domain do continue
    -- Only through a function whose result is not `domain` again.
    if ← isDefEq result domain then continue
    if let some down ← projection? result type (depth - 1) then
      return some (← withLocalDeclD `x domain fun x =>
        mkLambdaFVars #[x] (mkApp down (mkApp decl.toExpr x)).headBeta)
  let .const name _ := (← whnfR domain).getAppFn | return none
  let env ← getEnv
  unless isStructure env name do return none
  withLocalDeclD `x domain fun x => do
    for field in getStructureFieldsFlattened env name (includeSubobjectFields := false) do
      let value ← try mkProjection x field catch _ => continue
      let fieldType ← inferType value
      if ← isProp fieldType then continue
      if let some down ← projection? fieldType type (depth - 1) then
        return some (← mkLambdaFVars #[x] (mkApp down value).headBeta)
    return none

/-- Types bound in `e` by `∀`, `fun` or `∃`, or mentioned in
`Nonempty T` or `IsEmpty T`, that do not depend on bound variables. -/
def binderTypes (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut pending := [e]
  while !pending.isEmpty do
    let sub :: rest := pending | break
    pending := rest
    let type? : Option Expr := match sub with
      | .forallE _ type _ _ | .lam _ type _ _ => some type
      | _ => if sub.isAppOfArity ``Exists 2 then some sub.appFn!.appArg!
          else if sub.isAppOfArity ``Nonempty 1 || sub.isAppOfArity `IsEmpty 1 then
            some sub.appArg! else none
    if let some type := type? then
      unless type.hasLooseBVars || found.contains type do found := found.push type
    pending := match sub with
      | .forallE _ type body _ | .lam _ type body _ => type :: body :: pending
      | .app fn arg => fn :: arg :: pending
      | .mdata _ inner => inner :: pending
      | .letE _ type value body _ => type :: value :: body :: pending
      | .proj _ _ inner => inner :: pending
      | _ => pending
  return found

/-- `∀ P, (∀ x, P x) = True` and `∀ P, (∃ x, P x) = False` for an empty
`domain`, from `empty : domain → False`. -/
def emptinessEquations (domain empty : Expr) : MetaM (Array Expr) := do
  let .sort level ← whnf (← inferType domain) | return #[]
  let predicate ← mkArrow domain (mkSort .zero)
  withLocalDeclD `P predicate fun p => do
    let forallProof ← withLocalDeclD `x domain fun x => do
      mkLambdaFVars #[x] (← mkFalseElim (mkApp p x) (mkApp empty x))
    let forallEq ← mkLambdaFVars #[p] (← mkAppM ``eq_true #[forallProof])
    let existsType := mkApp2 (.const ``Exists [level]) domain p
    let existsProof ← withLocalDeclD `h existsType fun h => do
      let elim ← withLocalDeclD `x domain fun x => withLocalDeclD `hx (mkApp p x) fun hx => do
        mkLambdaFVars #[x, hx] (mkApp empty x)
      mkLambdaFVars #[h] (mkApp5 (.const ``Exists.elim [level]) domain p (mkConst ``False) h elim)
    let existsEq ← mkLambdaFVars #[p] (← mkAppM ``eq_false #[existsProof])
    -- An empty subtype `{x // q x}` (`↥s`): nothing satisfies `q`.
    let subtype ← whnfR domain
    let property? ← if subtype.isAppOfArity ``Subtype 2 then
        try
          let base := subtype.appFn!.appArg!
          let q := subtype.appArg!
          some <$> withLocalDeclD `x base fun x => do
            let refuted ← withLocalDeclD `hx (mkApp q x).headBeta fun hx => do
              let value ← mkAppOptM ``Subtype.mk #[base, q, x, hx]
              mkLambdaFVars #[hx] (mkApp empty (← mkExpectedTypeHint value domain))
            mkLambdaFVars #[x] (← mkAppM ``eq_false #[refuted])
        catch _ => pure none
      else pure none
    let nonemptyEq ← do
      let nonempty := mkApp (.const ``Nonempty [level]) domain
      let refuted ← withLocalDeclD `h nonempty fun h => do
        let elim ← withLocalDeclD `x domain fun x => mkLambdaFVars #[x] (mkApp empty x)
        mkLambdaFVars #[h] (mkApp4 (.const ``Nonempty.elim [level]) domain (mkConst ``False) h elim)
      mkAppM ``eq_false #[refuted]
    return #[forallEq, existsEq, nonemptyEq] ++ property?.toArray

/-- Open proposition-valued definitions of `type`, so that its quantifiers
become visible (`Function.Injective f`). A definitional change. -/
private def openPropositions (type : Expr) : MetaM Expr := do
  let steps ← IO.mkRef (64 : Nat)
  Meta.transform type (post := fun e => do
    if (← steps.get) == 0 then return .done e
    unless ← (try Meta.isProp e catch _ => pure false) do return .done e
    let some (_, body) ← (try UnfoldingPlan.step? e catch _ => pure none) | return .done e
    steps.modify (· - 1)
    return .visit body)

/-- A curried function with an empty index is unique even if the empty
index comes after other arguments. Construct its canonical value and
the equality to it by extensionality, without choosing any index. -/
private def canonicalFunction? (term domain eliminate : Expr) (collection : Option Expr)
    (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let .forallE _ argument result _ ← whnfD (← inferType term) | return none
  if result.hasLooseBVars then return none
  let pair ← withLocalDeclD `y argument fun y => do
    if ← isDefEq argument domain then
      let value ← match collection with
        | some value => pure (mkApp value y).headBeta
        | none => mkFalseElim result (mkApp eliminate y)
      let equation ← mkEq (mkApp term y) value
      return some (← mkLambdaFVars #[y] value,
        ← mkLambdaFVars #[y] (← mkFalseElim equation (mkApp eliminate y)))
    let some (value, proof) ← canonicalFunction? (mkApp term y) domain eliminate none fuel
      | return none
    return some (← mkLambdaFVars #[y] value, ← mkLambdaFVars #[y] proof)
  let some (value, pointwise) := pair | return none
  -- Keep the declared carrier of e.g. a matrix. A bare lambda has an
  -- arrow type, so simp's reducible matching can miss `eq_self` on the
  -- original carrier after rewriting both sides to that lambda.
  let declared ← inferType term
  let canonical ← if let some c := collection then pure c
    else if declared.isForall then pure value else mkExpectedTypeHint value declared
  let equation ← mkExpectedTypeHint (← mkAppM ``funext #[pointwise]) (← mkEq term canonical)
  return some (canonical, equation)

/-- Close as much of `goal` as the emptiness of `type` (`h : ¬ Nonempty type`)
gives; the remaining goal, if any. -/
private def simplifyEmptyCore (goal : MVarId) (type empty : Expr) : MetaM (Option MVarId) :=
  goal.withContext do
    let target ← openPropositions (← instantiateMVars (← goal.getType))
    let mut goal ← goal.replaceTargetDefEq target
    let mut domains := #[type] ++ binderTypes target
    -- Empty quantifiers in hypotheses can establish the goal too, and must
    -- disappear before the next export builds its signature.
    let declarations := (← getLCtx).getFVarIds
    for id in declarations do
      let decl ← id.getDecl
      if decl.isImplementationDetail then continue
      unless ← isProp decl.type do
        -- The domain of a local function into an empty type is empty too.
        if let .forallE _ argument result _ ← whnf (← instantiateMVars decl.type) then
          unless result.hasLooseBVars || argument.hasLooseBVars || domains.contains argument do
            domains := domains.push argument
        continue
      let opened ← openPropositions decl.type
      domains := domains ++ binderTypes opened
      goal ← goal.replaceLocalDeclDefEq id opened
    let mut theorems ← getSimpTheorems
    -- The emptiness equations alone, for a cheap first attempt.
    let mut emptiness : SimpTheorems := {}
    let mut instances := #[]
    -- Terms out of the empty type, rewritten to their canonical value in a
    -- first pass, outermost first: `simp` works bottom-up and would otherwise
    -- rewrite `f` in `f ⁻¹' s` or `g ∘ f` first, after which the equation of
    -- the whole term no longer matches. Prefer `∅` when the type supplies it.
    let mut canonicalEquations : Array (Expr × Expr × Bool) := #[]
    let collectionBudget ← Export.SearchBudget.create 256
    let mut emptyCollections : Std.HashMap Expr (Option Expr) := {}
    for domain in domains do
      let some down ← projection? domain type | continue
      let eliminate ← withLocalDeclD `x domain fun x => do
        mkLambdaFVars #[x] (mkApp empty (mkApp down x).headBeta)
      -- Mathlib's aggregate and data simplifications use IsEmpty instances.
      -- Build them from the checked eliminator rather than assuming them.
      if (← getEnv).contains `IsEmpty then
        let classType ← mkAppM `IsEmpty #[domain]
        let value ← mkAppM `IsEmpty.mk #[eliminate]
        let (instanceId, inner) ← goal.note `vampireEmptyDomain value (some classType)
        goal := inner
        instances := instances.push (mkFVar instanceId)
      for equation in ← emptinessEquations domain eliminate do
        theorems ← theorems.add (.other `emptyDomain) #[] equation
        emptiness ← emptiness.add (.other `emptyDomain) #[] equation
      -- All functions out of an empty type are equal: rewrite every local
      -- one, and every closed term of such a type in the goal and the
      -- hypotheses (`f ⁻¹' s : Set α`), to the canonical
      -- `fun y => (empty y).elim`, so that `P f` and `P g` become the same
      -- statement. A function-valued collection can use its existing `∅`,
      -- letting ordinary simp lemmas for empty collections apply.
      let mut locals : Array Expr := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do locals := locals.push decl.toExpr
      let mut statements := #[← goal.getType]
      for decl in ← goal.withContext getLCtx do
        if !decl.isImplementationDetail && (← isProp decl.type) then statements := statements.push decl.type
      let found ← IO.mkRef locals
      for statement in statements do
        Meta.forEachExpr statement fun e => do
          let known ← found.get
          if known.size < 64 && !e.hasLooseBVars && !e.hasMVar && (e.isApp || e.isFVar) &&
              !known.contains e then
            found.modify (·.push e)
      for term in ← found.get do
        let saved ← saveState
        try
          let declared ← instantiateMVars (← inferType term)
          -- A type with a single value once the domain is empty (`List α`,
          -- `Option α`, `Finset α`): every term of it is `default`, so `l`
          -- and `[]` become the same term.
          -- Functions have their canonical value below.
          if !(← whnfD declared).isForall && !(← isProp declared) && (← getEnv).contains `Unique &&
              !term.isAppOf ``Inhabited.default && (declared.find? (· == domain)).isSome then
            let unique ← goal.withContext <| withNewLocalInstances instances 0 <|
              synthInstance? (← mkAppM `Unique #[declared])
            if let some unique := unique then
              let equation ← goal.withContext <| mkAppOptM `Unique.eq_default #[declared, unique, term]
              -- A collection such as Set α may be a structure. Rewrite it
              -- before its arguments, so lemmas about ∅ can still fire.
              let collection ← goal.withContext <| withNewLocalInstances instances 0 <|
                collectionBudget.run do
                  let some inst ← synthInstance? (← mkAppM ``EmptyCollection #[declared])
                    | return none
                  let value ← mkAppOptM ``EmptyCollection.emptyCollection #[declared, inst]
                  let other ← mkAppOptM `Unique.eq_default #[declared, unique, value]
                  return some (← mkEqTrans equation (← mkEqSymm other))
              if let some proof := collection.join then
                unless term.isAppOf ``EmptyCollection.emptyCollection do
                  canonicalEquations := canonicalEquations.push (term, proof, true)
                continue
              theorems ← goal.withContext <| theorems.add (.other `emptyDomainUnique) #[] equation
              continue
          let .forallE _ argument result _ ← whnf declared | continue
          if result.hasLooseBVars || (← isProp declared) then continue
          let first ← isDefEq argument domain
          unless first || result.isForall do continue
          let mut collection := emptyCollections[declared]?.getD none
          if first && !emptyCollections.contains declared then
            let searched ← collectionBudget.run do
              let some inst ← synthInstance? (← mkAppM ``EmptyCollection #[declared]) | return none
              return some (← mkAppOptM ``EmptyCollection.emptyCollection #[declared, inst])
            collection := searched.getD none
            emptyCollections := emptyCollections.insert declared collection
          let some (canonical, equation) ← canonicalFunction? term domain eliminate collection 4
            | continue
          if term == canonical then continue
          canonicalEquations := canonicalEquations.push (term, equation, collection.isSome)
          if collection.isNone then
            theorems ← theorems.add (.other `emptyDomainFunction) #[] equation
        catch _ => saved.restore
    -- A hypothesis that the emptiness alone refutes (`Nonempty ↥s` with `s`
    -- in an empty type) closes the goal before any rewriting of terms, which
    -- can get stuck on instances over the rewritten terms.
    if let some closed ← (do
        let context ← Simp.mkContext { maxSteps := 2048 } #[emptiness] (← getSimpCongrTheorems)
        let saved ← saveState
        try
          let hypotheses ← goal.withContext do
            (← getLCtx).foldlM (init := #[]) fun acc decl => do
              if decl.isImplementationDetail then return acc
              return if ← isProp decl.type then acc.push decl.fvarId else acc
          let (result, _) ← goal.withContext <| withNewLocalInstances instances 0 <|
            simpGoal goal context (fvarIdsToSimp := hypotheses)
          if result.isNone then return some none
          saved.restore
          return none
        catch error =>
          if error.isInterrupt || error.isRuntime then throw error
          saved.restore
          return none : MetaM (Option (Option MVarId))) then
      return closed
    -- The first pass rewrites maximal terms and terms with a designated `∅`.
    let firstEquations := canonicalEquations.filterMap fun (term, equation, collection) =>
      let inner := canonicalEquations.any fun (other, _, _) =>
        other != term && (other.find? (· == term)).isSome
      if collection || !inner then some equation else none
    if !firstEquations.isEmpty then
      let mut firstPass : SimpTheorems := {}
      for equation in firstEquations do
        firstPass ← goal.withContext <| firstPass.add (.other `emptyDomainCanonical) #[] equation
      let context ← Simp.mkContext { maxSteps := 2048 } #[firstPass] (← getSimpCongrTheorems)
      let saved ← saveState
      try
        -- The target and the hypotheses, but not the emptiness assumption
        -- and instances, which the later equations refer to.
        let keep := (collectFVars {} empty).fvarIds ++ instances.map (·.fvarId!)
        let hypotheses ← goal.withContext do
          (← getLCtx).foldlM (init := #[]) fun acc decl => do
            if decl.isImplementationDetail || keep.contains decl.fvarId then return acc
            return if ← isProp decl.type then acc.push decl.fvarId else acc
        let (result, _) ← simpGoal goal context (fvarIdsToSimp := hypotheses)
        let some (_, result) := result | return none
        goal := result
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        saved.restore
    let context ← Simp.mkContext { maxSteps := 2048 } #[theorems] (← getSimpCongrTheorems)
    let saved ← saveState
    try
      let (result, _) ← goal.withContext <| withNewLocalInstances instances 0 <| simpAll goal context
      -- What remains goes back to the hammer, whose sorts are nonempty: the
      -- `IsEmpty` instances (their law `∀ x, False` would refute any
      -- problem) leave with the simplification that used them.
      let some result := result | return none
      return some (← result.tryClearMany (instances.map (·.fvarId!)))
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      trace[vampire] "empty-domain simplification failed: {error.toMessageData}"
      saved.restore
      -- The `IsEmpty` instances must not reach the hammer either: their law
      -- `∀ x, False` contradicts its nonempty sorts.
      return some (← goal.tryClearMany (instances.map (·.fvarId!)))

private def simplifyEmpty (goal : MVarId) (type empty : Expr)
    (budget? : Option Export.SearchAllowance := none) : MetaM (Option MVarId) := do
  let budget ← match budget? with
    | some budget => pure budget
    | none => Export.SearchAllowance.create 4000
  let result ← budget.run (simplifyEmptyCore goal type empty)
  return result.getD (some goal)

def closeEmpty (goal : MVarId) (type : Expr) (h : FVarId)
    (budget? : Option Export.SearchAllowance := none) : MetaM (Option MVarId) :=
  goal.withContext do
    -- A value of `type` from the local context (`f.toFun default` for
    -- `f : V ↪ W` and an inhabited `V`) refutes the assumption directly.
    let saved ← saveState
    let budget ← IO.mkRef 64
    let mut candidates ← Export.Internal.localWitnessCandidates
    -- Earlier nonempty assumptions may now supply the arguments of a
    -- constructor of this indexed family. localDomainWitness checks the
    -- result index and constructs every argument within the same budget.
    if let .const name levels := type.getAppFn then
      if let some (.inductInfo info) := (← getEnv).find? name then
        if info.numIndices > 0 then
          let params := type.getAppArgs.extract 0 info.numParams
          for ctor in info.ctors.take 8 do
            candidates := candidates.push (mkAppN (mkConst ctor levels) params)
    if let some value ← Export.Internal.localDomainWitness type candidates budget 3 then
      let contradiction := mkApp (mkFVar h) (← mkAppM ``Nonempty.intro #[value])
      if ← isDefEq (← inferType contradiction) (mkConst ``False) then
        goal.assign (← mkFalseElim (← goal.getType) contradiction)
        return none
    saved.restore
    let empty ← withLocalDeclD `x type fun x => do
      mkLambdaFVars #[x] (mkApp (mkFVar h) (← mkAppM ``Nonempty.intro #[x]))
    let some remaining ← simplifyEmpty goal type empty budget? | return none
    -- Likewise the assumption `¬ Nonempty type`, once used.
    return some (← remaining.tryClear h)

/-- Construct a proof of emptiness when there is positive evidence.
Failure leaves the domain's inhabitation unknown. -/
def emptyProof? (type : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `x type fun x => do
    -- IsEmpty is supplied by mathlib; keep the core-only library usable.
    if (← getEnv).contains `IsEmpty then
      if let .some inst ← trySynthInstance (← mkAppM `IsEmpty #[type]) then
        let proof ← mkAppOptM `IsEmpty.false #[some type, some inst, some x]
        return some (← mkLambdaFVars #[x] proof)
    -- Core-only environments lack IsEmpty. Eliminate any inductive
    -- with no constructors, including types behind reducible aliases.
    if let .const name _ := (← whnf type).getAppFn then
      if let some (.inductInfo info) := (← getEnv).find? name then
        if info.ctors.isEmpty then
          let goal ← mkFreshExprMVar (mkConst ``False)
          if (← goal.mvarId!.cases x.fvarId!).isEmpty then
            return some (← mkLambdaFVars #[x] (← instantiateMVars goal))
    let nonempty ← mkAppM ``Nonempty #[type]
    let negative ← mkAppM ``Not #[nonempty]
    let eliminate ← mkArrow type (mkConst ``False)
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let saved ← saveState
      if ← isDefEq decl.type eliminate then return some decl.toExpr
      saved.restore
      if ← isDefEq decl.type negative then
        let proof := mkApp decl.toExpr (← mkAppM ``Nonempty.intro #[x])
        return some (← mkLambdaFVars #[x] proof)
      saved.restore
    return none

/-- A bounded contradiction attempt can also eliminate impossible indices.
Keep only a closed derivation relative to the context that uses the new value.
The caller supplies the heartbeat budget. -/
def searchEmpty? (type : Expr) : MetaM (Option Expr) := do
  if let some proof ← emptyProof? type then return some proof
  withLocalDeclD `x type fun x => do
    let goal ← mkFreshExprMVar (mkConst ``False)
    unless ← goal.mvarId!.contradictionCore { searchFuel := 4 } do return none
    let body ← instantiateMVars goal
    if body.hasMVar || !body.containsFVar x.fvarId! then return none
    return some (← mkLambdaFVars #[x] body)

/-- A known-empty type is simplified directly, without asking the external
prover for a contradiction under an inconsistent nonempty assumption. -/
def simplifyKnownEmpty? (goal : MVarId) (type : Expr)
    (budget? : Option Export.SearchAllowance := none) : MetaM (Option (Option MVarId)) :=
  goal.withContext do
    let empty? ← emptyProof? type
    let some empty := empty? | return none
    return some (← simplifyEmpty goal type empty budget?)

/-- Prefer the actual missing exported type, including closed composites such
as a subtype or Fin n. Only types closed over the restored goal may be used. -/
def missingCandidates (message : MessageData) : MetaM (Array Expr) := do
  if let some type := Export.missingDomainType? message then
    let context ← getLCtx
    if !type.hasMVar && !type.hasLooseBVars &&
        (collectFVars {} type).fvarIds.all context.contains then
      return #[type]
  return (← candidates).extract 0 4

/-- `goal` under the assumption `h : Nonempty type`, with an `Inhabited type`
instance: the goal to prove, and the proof of `Nonempty type → goal` it fills. -/
def assume (goal : MVarId) (type : Expr) : MetaM (MVarId × Expr) := goal.withContext do
  let .sort level ← whnf (← inferType type) | throwError "{type} is not a type"
  let nonempty := mkApp (.const ``Nonempty [level]) type
  let assumed ← mkFreshExprSyntheticOpaqueMVar (mkForall `nonempty .default nonempty (← goal.getType))
  let (h, inner) ← assumed.mvarId!.intro1
  let inhabited := mkApp (.const ``Inhabited [level]) type
  let value := mkApp2 (.const ``Classical.inhabited_of_nonempty [level]) type (mkFVar h)
  let inner ← inner.assert `inhabited inhabited value
  let (_, inner) ← inner.intro1
  return (inner, assumed)

/-- Try the empty case with the checked inputs cited by the refutation.
Use only proof hypotheses from those inputs and the emptiness assumption. -/
private def closeWithInputs (goal : MVarId) (type : Expr) (h : FVarId) (inputs : Array Expr)
    (budget? : Option Export.SearchAllowance) : MetaM Bool := do
  if inputs.isEmpty then return false
  let saved ← saveState
  let closed ← observing do
    let excluded ← goal.withContext do
      let used := (inputs.foldl collectFVars {}).fvarIds
      (← getLCtx).foldlM (init := #[]) fun excluded decl => do
        if decl.fvarId == h || used.contains decl.fvarId then return excluded
        return if ← isProp decl.type then excluded.push decl.fvarId else excluded
    let mut goal ← goal.tryClearMany excluded
    let context ← goal.withContext getLCtx
    if excluded.any context.contains then return false
    for input in inputs do
      if input.isFVar then continue
      let (_, inner) ← goal.note `vampireReplayInput input
      goal := inner
    return (← closeEmpty goal type h budget?).isNone
  match closed with
  | .ok true => return true
  | .error error => if error.isInterrupt || error.isRuntime then throw error
  | .ok false => pure ()
  saved.restore
  return false

/-- Use a proof conditional on inhabitation and keep the complementary
case in the original context, before any premise filtering or simplification. -/
def splitWithProof (goal : MVarId) (type proof : Expr) (name : Name := `nonempty) :
    MetaM ByCasesSubgoal := goal.withContext do
  let .sort level ← whnf (← inferType type) | throwError "{type} is not a type"
  let (nonempty, empty) ← goal.byCases (mkApp (.const ``Nonempty [level]) type) name
  nonempty.mvarId.assign (mkApp proof (mkFVar nonempty.fvarId))
  return empty

/-- Close `goal` with the proof `assumed : Nonempty type → goal` found under the
assumption. Unused, the assumption is dropped; otherwise the goal is split on
`Nonempty type`, and the empty case is returned if `closeEmpty` leaves anything. -/
def discharge (goal : MVarId) (type : Expr) (assumed : Expr)
    (budget? : Option Export.SearchAllowance := none) (inputs : Array Expr := #[])
    (preserve : Array Expr := #[]) :
    MetaM (Option MVarId) := goal.withContext do
  -- Reduce the application introduced by `assume` for the Inhabited
  -- instance. Normalizing the entire refutation here can duplicate shared
  -- subproofs exponentially. A remaining occurrence conservatively triggers
  -- the empty case.
  let proof ← instantiateMVars assumed
  if let .lam _ _ body _ := proof then
    let body := body.headBeta
    unless body.hasLooseBVars do
      trace[vampire] "The proof does not use the inhabitant of {type}"
      goal.assign body
      return none
  let empty ← splitWithProof goal type proof
  let excluded ← empty.mvarId.withContext do
    Export.Internal.onlyExcludedProofs
      (inputs ++ preserve ++ #[mkFVar empty.fvarId, ← empty.mvarId.getType])
  let emptyGoal ← empty.mvarId.tryClearMany excluded
  if excluded.any (← emptyGoal.withContext getLCtx).contains then
    throwError "could not restrict the empty case to the selected proof dependencies"
  if ← closeWithInputs emptyGoal type empty.fvarId inputs budget? then
    trace[vampire] "Lean closed the empty case of {type} using the cited premises"
    return none
  closeEmpty emptyGoal type empty.fvarId budget?

end VampireHammer.EmptyDomains
