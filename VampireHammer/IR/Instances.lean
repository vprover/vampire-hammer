import Lean
import VampireHammer.IR.Basic
import VampireHammer.Options

/-!
# Instances

Type class instances in the problem, before reification. Instance arguments
should not reach the prover as terms: they make terms large, and their class
types become sorts with no element at every type. The reifier specializes a
constant to its closed, ground instance arguments
(`ReifyConfig.specializeInstances`). For this to connect the facts, the same
operation must be the same symbol everywhere. Two preparations ensure that:

* **Monomorphization by matching.** A polymorphic fact whose terms carry
  instance arguments, such as `add_comm : ∀ {α} [AddCommMagma α] (a b : α), …`
  or `List.append_assoc`, is instantiated where it meets the problem: its type
  parameters and universe levels are pattern variables, matched against the
  ground occurrences of the same constants in the other facts, and its
  instance binders are synthesized. Each match gives a ground fact with the
  correspondingly applied proof. A polymorphic fact without instance arguments
  stays polymorphic (TF1/TH1).
* **Instance equations** (the alternative to monomorphization, see
  `instanceEquations`): the polymorphic fact stays polymorphic, and the
  definitional equalities between its instance terms at the matches and the
  problem's are exported as equations proved by `rfl`, so that the prover
  instantiates the fact itself.
* **Canonical instances.** Closed instance terms that are definitionally equal
  at instance transparency are replaced by one representative (the first one
  met, so the negated goal's), so that `instHAdd ℕ instAddNat` and the path
  through `AddCommMagma.toAdd …` become one symbol.

Both are definitional: every statement stays definitionally equal to its
proof's type.
-/

namespace VampireHammer.IR

open Lean Meta

/-- A Lean fact to translate. -/
structure Source where
  name : Name
  role : Role := .axiom
  statement : Expr
  proof? : Option Expr := none
  deriving Inhabited

namespace Instances

/-- For an application `@f a₁ … aₙ` of a constant, the prefix up to its last
instance argument, if no explicit argument other than a raw literal precedes
it: the part the reifier specializes. A raw literal is a fixed parameter like
a type (`2` in `@OfNat.ofNat ℤ 2 inst`). -/
def instancePrefix? (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  unless fn.isConst do return none
  let args := e.getAppArgs
  let info ← getFunInfoNArgs fn args.size
  let some last := (List.range args.size).reverse.find? fun i =>
      info.paramInfo[i]?.any (·.binderInfo.isInstImplicit)
    | return none
  for i in [:last + 1] do
    -- An explicit type (`α` of the class proposition `OrderClosedTopology α`)
    -- belongs to the prefix like an implicit one; an explicit term does not.
    if info.paramInfo[i]?.any (·.binderInfo.isExplicit) && !args[i]!.consumeMData.isLit &&
        !(← try isType args[i]! catch _ => pure false) then
      return none
  return some (mkAppN fn (args.extract 0 (last + 1)))

/-- The closed instance prefixes of the subterms of `e`, outermost first. -/
partial def prefixes (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec visit (e : Expr) : MetaM Unit := do
    match e with
    | .app .. =>
      -- The prefix must be closed, not the application: in `x ∈ zs` under
      -- `∃ x`, the prefix `@Membership.mem ℕ (List ℕ) inst` is.
      if let some p ← (try instancePrefix? e catch _ => pure none) then
        unless p.hasLooseBVars || (← found.get).contains p do found.modify (·.push p)
      visit e.getAppFn
      for arg in e.getAppArgs do visit arg
    | .lam _ d b _ | .forallE _ d b _ => visit d; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ e | .proj _ _ e => visit e
    | _ => pure ()
  visit e
  found.get

/-- Heads whose type arguments say nothing about a fact: they occur at
every type. -/
private def logicalHeads : Array Name :=
  #[``Eq, ``Ne, ``HEq, ``Iff, ``Not, ``And, ``Or, ``Exists, ``ite, ``dite, ``Decidable,
    ``id, ``Function.comp]

/-- For an application `@f τ₁ … τₖ a₁ …` of a constant that is not itself a
type, the prefix of its leading type arguments (`@Multiset.map α β`). -/
def typePrefix? (e : Expr) : MetaM (Option Expr) := do
  let .const head _ := e.getAppFn | return none
  if logicalHeads.contains head then return none
  -- Under binders `e` can have loose bound variables, which `isType` must not
  -- see: only closed arguments and closed prefixes are inspected.
  let args := e.getAppArgs
  let mut k := 0
  while h : k < args.size do
    if args[k].hasLooseBVars then break
    unless ← (try isType args[k] catch _ => pure false) do break
    k := k + 1
  if k == 0 then return none
  let p := mkAppN e.getAppFn (args.extract 0 k)
  -- A type itself (`Multiset α`), not an operation on types.
  if k == args.size && (← (try isType p catch _ => pure true)) then return none
  return some p

/-- The closed type prefixes (`typePrefix?`) of the subterms of `e`. -/
partial def typePrefixes (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec visit (e : Expr) : MetaM Unit := do
    match e with
    | .app .. =>
      if let some p ← (try typePrefix? e catch _ => pure none) then
        unless p.hasLooseBVars || (← found.get).contains p do found.modify (·.push p)
      visit e.getAppFn
      for arg in e.getAppArgs do visit arg
    | .lam _ d b _ | .forallE _ d b _ => visit d; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ e | .proj _ _ e => visit e
    | _ => pure ()
  visit e
  found.get

/-- Run the type-prefix fallback of `monomorphize` with a heartbeat budget of
its own (20 000), counted from now. -/
private def withFallbackBudget (x : MetaM α) : MetaM α := do
  let numHeartbeats ← IO.getNumHeartbeats
  withTheReader Core.Context (fun s => { s with initHeartbeats := numHeartbeats, maxHeartbeats := 20000 * 1000 }) x

/-- The leading binders of a statement that monomorphization instantiates:
type parameters and instance binders, in order, up to the first other binder.
`true` for a type parameter. -/
private def leadingBinders (statement : Expr) : MetaM (Array Bool) :=
  forallTelescopeReducing statement fun xs _ => do
    let mut kinds := #[]
    for x in xs do
      let type ← inferType x
      if type.isSort && !(← isProp x) && type != mkSort .zero then kinds := kinds.push true
      else if (← isClass? type).isSome then kinds := kinds.push false
      else break
    return kinds

/-- One instantiation: the type arguments (one per type parameter) and the
universe levels of the fact's own level parameters. -/
private structure Instantiation where
  types : Array Expr
  levels : List Level

/-- Instantiate a source at type arguments and levels, synthesizing its
instance binders. `none` if an instance does not synthesize. -/
private def instantiate (source : Source) (levelParams : List Name) (kinds : Array Bool)
    (inst : Instantiation) : MetaM (Option Source) := do
  let statement := source.statement.instantiateLevelParams levelParams inst.levels
  let proof? := source.proof?.map (·.instantiateLevelParams levelParams inst.levels)
  let mut type := statement
  let mut args := #[]
  let mut types := inst.types.toList
  for typeParam in kinds do
    let .forallE _ domain body _ ← whnf type | return none
    let arg ← if typeParam then
        let some t := types.head? | return none
        types := types.tail
        pure t
      else
        let some value ← synthInstance? domain | return none
        pure value
    unless ← isDefEq (← inferType arg) domain do return none
    args := args.push arg
    type := body.instantiate1 arg
  let statement ← instantiateMVars (← Core.betaReduce type)
  if statement.hasMVar then return none
  return some { source with statement, proof? := proof?.map (mkAppN · args) }

/-- Whether the type arguments of `pattern` unify with those of `ground`
(applications of one head), ignoring the other arguments. Assigns the
pattern's type variables; `false` if there is no type argument. -/
private def typeArgumentsMatch (pattern ground : Expr) : MetaM Bool := do
  unless pattern.getAppNumArgs == ground.getAppNumArgs do return false
  let mut compared := false
  for (p, g) in pattern.getAppArgs.zip ground.getAppArgs do
    unless ← isType g do continue
    unless ← withTransparency .instances (isDefEq p g) do return false
    compared := true
  return compared

/-- Instantiations of a polymorphic source that make its instance prefixes
meet the ground prefixes `ground`, found by matching one pattern after the
other (each either matched to a ground prefix or skipped). With
`typePatterns`, the source's type prefixes (`typePrefixes`) are patterns too,
after the instance prefixes. -/
private partial def instantiations (source : Source) (levelParams : List Name) (kinds : Array Bool)
    (ground : Array Expr) (limit : Nat) (typePatterns : Bool := false) :
    MetaM (Array Instantiation) := do
  let levelMVars ← levelParams.mapM fun _ => mkFreshLevelMVar
  let statement := source.statement.instantiateLevelParams levelParams levelMVars
  let (vars, _, body) ← forallMetaBoundedTelescope statement kinds.size
  let typeVars := (vars.zip kinds).filterMap fun (v, typeParam) => if typeParam then some v else none
  -- The body's only metavariables are the pattern variables. The instance
  -- binders are patterns too: `[OrderTopology α]` of
  -- `OrderTopology.to_orderClosedTopology` meets the problem's
  -- `OrderTopology ℝ` where its conclusion meets nothing.
  let mut binderPatterns := #[]
  for (v, typeParam) in vars.zip kinds do
    unless typeParam do binderPatterns := binderPatterns ++ (← prefixes (← inferType v))
  let patterns := ((← prefixes body) ++ binderPatterns).filter (·.hasMVar)
  let patterns ← if typePatterns then
      pure (patterns ++ ((← typePrefixes body).filter fun p => p.hasMVar && !patterns.contains p))
    else pure patterns
  let found ← IO.mkRef (#[] : Array Instantiation)
  let attempts ← IO.mkRef (256 : Nat)
  let rec search (i : Nat) : MetaM Unit := do
    if (← found.get).size ≥ limit || (← attempts.get) == 0 then return
    let types ← typeVars.mapM instantiateMVars
    if types.all (!·.hasMVar) then
      let levels ← levelMVars.mapM instantiateLevelMVars
      let levels := levels.map fun l => if l.hasMVar then .zero else l
      let candidate : Instantiation := { types, levels }
      unless (← found.get).any (fun c => c.types == types && c.levels == levels) do
        found.modify (·.push candidate)
      return
    let some pattern := patterns[i]? | return
    let pattern ← instantiateMVars pattern
    let .const head _ := pattern.getAppFn | search (i + 1)
    -- A pattern without an open type variable cannot extend the
    -- instantiation: the instances are synthesized from the types
    -- (`instantiate`). Branching on it would only repeat the same
    -- instantiation and spend the attempts that other ground prefixes need
    -- (`iInf_le` at `β` along every instance path, never at `α`).
    let openTypes ← typeVars.filterM fun v => return !(← v.mvarId!.isAssigned)
    unless (pattern.findMVar? fun m => openTypes.any (·.mvarId! == m)).isSome do
      search (i + 1)
      return
    for g in ground do
      unless g.getAppFn.isConstOf head do continue
      attempts.modify (· - 1)
      let saved ← saveState
      if ← withTransparency .instances (isDefEq pattern g) then
        search (i + 1)
      else
        saved.restore
        -- The instance arguments may reach one instance by another path
        -- (`toPreorder (… toSemilatticeInf (… ?inst))` against the ground
        -- `Real.instPreorder`), which unification cannot invert. The type
        -- arguments alone determine an instantiation; `instantiate`
        -- synthesizes its instances.
        if ← typeArgumentsMatch pattern g then search (i + 1)
      saved.restore
    search (i + 1)
  search 0
  found.get

/-- Replace each polymorphic source whose instance prefixes meet ground ones
by its ground instances (at most `limit` each). Sources without type
parameters, without instance prefixes or without any match are kept. Level
parameters other than `fixedLevels` (the declaration's) are instantiated too. -/
def monomorphize (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8)
    (typeFallback : Name → Bool := fun _ => false) : MetaM (Array Source) := do
  let mut ground := #[]
  for source in sources do
    for p in ← prefixes source.statement do
      if !p.hasMVar && !ground.contains p then ground := ground.push p
  -- The closed type prefixes of the sources, computed on first use. In
  -- problems with heavy types (category theory), checking which arguments are
  -- types can be costly: bounded, and none on a timeout.
  let typeGroundRef ← IO.mkRef (none : Option (Array Expr))
  let typeGroundOf : MetaM (Array Expr) := do
    if let some cached ← typeGroundRef.get then return cached
    let collect : MetaM (Array Expr) := do
      let mut typeGround := #[]
      for source in sources do
        for p in ← typePrefixes source.statement do
          if !p.hasMVar && !typeGround.contains p then typeGround := typeGround.push p
      return typeGround
    let typeGround ← tryCatchRuntimeEx (withFallbackBudget collect) fun _ => pure #[]
    typeGroundRef.set (some typeGround)
    return typeGround
  let mut result := #[]
  for source in sources do
    let kinds ← leadingBinders source.statement
    unless kinds.any id do
      result := result.push source
      continue
    let levelParams := (collectLevelParams {} source.statement).params.toList.filter
      (!fixedLevels.contains ·)
    let saved ← saveState
    let mut insts ← try instantiations source levelParams kinds ground limit catch _ => pure #[]
    saved.restore
    -- A type parameter that no instance prefix determines (`γ` of
    -- `Multiset.bind_singleton`, which only `Multiset.map` mentions): match
    -- the type prefixes too, for a premise that has no instance otherwise.
    -- Not generally: matched against every operation, they make noise
    -- instances, and generated laws (`eta_law`) are meant to stay polymorphic.
    if insts.isEmpty && typeFallback source.name then
      let typeGround ← typeGroundOf
      unless typeGround.isEmpty do
        let attempt := instantiations source levelParams kinds (ground ++ typeGround) limit true
        insts ← tryCatchRuntimeEx (withFallbackBudget attempt) fun _ => pure #[]
        saved.restore
    let mut instances := #[]
    for (inst, i) in insts.zipIdx do
      let saved ← saveState
      match ← (try instantiate source levelParams kinds inst catch _ => pure none) with
      | some instance_ =>
        instances := instances.push { instance_ with name := source.name.appendIndexAfter i }
      | none => saved.restore
    trace[vampire] "IR monomorphization: {source.name}: {instances.size} instance(s)"
    result := result ++ (if instances.isEmpty then #[source] else instances)
  return result

/-- The ground instance prefixes of the sources: closed and without
metavariables, so not under a fact's own type parameters. -/
private def groundPrefixes (sources : Array Source) : MetaM (Array Expr) := do
  let mut ground := #[]
  for source in sources do
    for p in ← prefixes source.statement do
      if !p.hasMVar && !ground.contains p then ground := ground.push p
  return ground

/-- The closed instance terms of `e`: applications of instances and class
parent projections (`PartialOrder.toPreorder (…)`, `Real.instPreorder`)
without bound or metavariables, with their class types. -/
private partial def instanceTerms (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let rec visit (t : Expr) : MetaM Unit := do
    match t with
    | .app .. | .const .. =>
      if !t.hasLooseBVars && !t.hasMVar && !(← found.get).any (·.1 == t) then
        if let .const head _ := t.getAppFn then
          let instanceHead ← pure (← isInstance head) <||> (do
            return (← getProjectionFnInfo? head).any (·.fromClass))
          if instanceHead then
            let type ← instantiateMVars (← inferType t)
            if (← isClass? type).isSome then found.modify (·.push (t, type))
      if t.isApp then
        visit t.getAppFn
        for arg in t.getAppArgs do visit arg
    | .lam _ d b _ | .forallE _ d b _ => visit d; visit b
    | .letE _ ty v b _ => visit ty; visit v; visit b
    | .mdata _ inner | .proj _ _ inner => visit inner
    | _ => pure ()
  visit e
  found.get

/-- *Instance equations* instead of instantiated facts: a polymorphic fact
stays polymorphic, with its instances as variables of class sorts, and the
prover gets the definitional equalities it needs to use it.

Each polymorphic source is matched against the ground instance prefixes as in
`monomorphize`. For a match, the source is instantiated in Lean only to read
off its ground instance prefixes. Each of them that is definitionally equal (at
instance transparency) to a ground prefix of the problem with the same head
but differs syntactically can also give, for each pair of definitionally
equal instance arguments of the same type, an equation proved by
`rfl`. For `add_comm` and a goal on `ℕ`:
`instHAdd(toAdd(I)) = instHAdd(instAddNat)`, with `I` the synthesized
`AddCommMagma ℕ` instance. Superposition into the lemma unifies its instance
variable with `I` and rewrites its operation to the goal's. Returns only the
equations (at most `limit` matches per source). -/
def instanceEquations (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8) :
    MetaM (Array Source) := do
  let canEquate (l r : Expr) : MetaM Bool :=
    withNewMCtxDepth <| withTransparency .instances do
      return (← isDefEq l r) && (← isDefEq (← inferType l) (← inferType r))
  let ground ← groundPrefixes sources
  -- The problem's own instance terms, by class type: an instantiated fact may
  -- reach one of them by another path (a lattice's `toSemilatticeInf` where
  -- the goal has `Real.instPreorder`).
  let mut groundInstances : Array (Expr × Expr) := #[]
  for source in sources do
    if (← leadingBinders source.statement).any id then continue
    for (term, type) in ← (try instanceTerms source.statement catch _ => pure #[]) do
      unless groundInstances.any (·.1 == term) do groundInstances := groundInstances.push (term, type)
  let mut equations : Array Source := #[]
  let mut seen : Array (Expr × Expr) := #[]
  for source in sources do
    let kinds ← leadingBinders source.statement
    unless kinds.any id do continue
    let levelParams := (collectLevelParams {} source.statement).params.toList.filter
      (!fixedLevels.contains ·)
    let saved ← saveState
    let insts ← try instantiations source levelParams kinds ground limit catch _ => pure #[]
    saved.restore
    for inst in insts do
      let saved ← saveState
      let some instance_ ← (try instantiate source levelParams kinds inst catch _ => pure none)
        | saved.restore; continue
      for lemmaPrefix in ← prefixes instance_.statement do
        if lemmaPrefix.hasMVar then continue
        for g in ground do
          unless g.getAppFn == lemmaPrefix.getAppFn && g != lemmaPrefix do continue
          let lemmaArgs := lemmaPrefix.getAppArgs
          let groundArgs := g.getAppArgs
          unless lemmaArgs.size == groundArgs.size do continue
          unless ← canEquate lemmaPrefix g do continue
          -- A prefix that is a whole value (a numeral `@OfNat.ofNat ℤ 2 inst`)
          -- may be one atom for the reifier, which then never shows its
          -- instance argument: equate the two values themselves too.
          if !(← whnfR (← inferType g)).isForall && !seen.contains (lemmaPrefix, g) then
            let statement ← mkEq lemmaPrefix g
            let proof ← mkExpectedTypeHint (← mkEqRefl lemmaPrefix) statement
            if ← isDefEq (← inferType proof) statement then
              seen := seen.push (lemmaPrefix, g)
              equations := equations.push
                { name := Name.mkSimple s!"instance_eq_{equations.size}", statement, proof? := some proof }
          let info ← getFunInfoNArgs lemmaPrefix.getAppFn lemmaArgs.size
          for i in [:lemmaArgs.size] do
            unless info.paramInfo[i]?.any (·.binderInfo.isInstImplicit) do continue
            let (l, r) := (lemmaArgs[i]!, groundArgs[i]!)
            if l == r || seen.contains (l, r) then continue
            -- Equal applications need not have equal arguments. In particular
            -- the zero and one of AddChar coincide, but their dictionaries
            -- have types OfNat _ 0 and OfNat _ 1. Check both the index and
            -- the argument before forming a homogeneous equality.
            unless ← canEquate l r do continue
            let statement ← mkEq l r
            let proof ← mkExpectedTypeHint (← mkEqRefl l) statement
            unless ← isDefEq (← inferType proof) statement do continue
            seen := seen.push (l, r)
            equations := equations.push
              { name := Name.mkSimple s!"instance_eq_{equations.size}", statement, proof? := some proof }
      -- Instance terms of the instantiated fact that are another path to
      -- one of the problem's instances: `l = g`, proved by `rfl`.
      for (l, type) in ← (try instanceTerms instance_.statement catch _ => pure #[]) do
        if equations.size ≥ 64 then break
        for (g, groundType) in groundInstances do
          if l == g || groundType != type || seen.contains (l, g) then continue
          unless ← withNewMCtxDepth <| withTransparency .instances (isDefEq l g) do continue
          let statement ← mkEq l g
          let proof ← mkExpectedTypeHint (← mkEqRefl l) statement
          unless ← isDefEq (← inferType proof) statement do continue
          seen := seen.push (l, g)
          equations := equations.push
            { name := Name.mkSimple s!"instance_eq_{equations.size}", statement, proof? := some proof }
      saved.restore
    trace[vampire] "IR instance equations after {source.name}: {equations.size}"
  return equations

/-- Heterogeneous operator classes, which `instH…` instances reduce to their
homogeneous versions. -/
private def heterogeneousOperations : Array Name := #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul,
  ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``HSMul.hSMul, `HVAdd.hVAdd, ``HAppend.hAppend,
  ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight]

/-- Whether `e` applies a class operation (a projection function of a class). -/
private def classOperation? (e : Expr) : MetaM (Option Name) := do
  let .const name _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  unless info.fromClass do return none
  return some name

/-- Identify an applied operation independently of its operands. -/
private def operationKey? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  unless (← classOperation? e).isSome do return none
  let some prefixExpr ← instancePrefix? e | return none
  unless prefixExpr.getAppNumArgs < e.getAppNumArgs do return none
  return some (prefixExpr, e.getAppNumArgs)

private structure InstanceUnfolding where
  statement : Expr
  proof : Expr
  resultOperation? : Option (Expr × Nat)
  wrapperOnly : Bool := false

/-- *Instance unfolding equations*: a class operation applied to a concrete
instance (not a local instance variable) unfolds definitionally, one step at
instance transparency, to another class operation when the instance is built
structurally: `(f ⊔ g) x` at `Pi.instMax` is `f x ⊔ g x`, and `pure b` at
`List.instPure` is `[b]` (a constructor application). The prover cannot
see that; export `∀ x̄, op inst x̄ = unfolded`, with the explicit arguments
generalized, proved by `rfl`. Unfoldings into an implementation (`a + b` at
`instAddNat` to `Nat.add a b`) are not exported. A heterogeneous wrapper's
renaming is retained when the underlying operation also occurs in the problem
or connects two wrapper spellings. At most `limit` equations. -/
def instanceUnfoldings (sources : Array Source) (limit : Nat := 32) : MetaM (Array Source) := do
  let found ← IO.mkRef (#[] : Array Source)
  let seen ← IO.mkRef (#[] : Array (Expr × Nat))
  let vocabulary ← IO.mkRef ({} : Std.HashSet (Expr × Nat))
  let wrappers ← IO.mkRef (#[] : Array InstanceUnfolding)
  let original ← getLCtx
  let add (equation : InstanceUnfolding) : MetaM Unit := do
    let index := (← found.get).size
    let proof ← mkExpectedTypeHint equation.proof equation.statement
    found.modify fun equations => equations.push {
      name := Name.mkSimple s!"instance_unfolding_{index}"
      statement := equation.statement
      proof? := some proof }
  for source in sources do
    let _ ← Meta.transform source.statement (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      let some _ ← classOperation? e | return .continue
      if let some key ← operationKey? e then
        if (collectFVars {} key.1).fvarIds.all original.contains then
          vocabulary.modify (·.insert key)
      let fn := e.getAppFn
      let args := e.getAppArgs
      let info ← getFunInfoNArgs fn args.size
      -- The prefix up to the instance: types and the instance itself.
      let some instIndex := (List.range args.size).find? fun i =>
          info.paramInfo[i]?.any (·.binderInfo.isInstImplicit)
        | return .continue
      let inst := args[instIndex]!
      if inst.isFVar || inst.hasLooseBVars then return .continue
      let fixed := args.extract 0 (instIndex + 1)
      -- `transform` opens binders as fvars: the prefix must not mention them,
      -- or the equation would leak them.
      unless (collectFVars {} (mkAppN fn fixed)).fvarIds.all original.contains do return .continue
      let key := (mkAppN fn fixed, args.size)
      if (← seen.get).contains key then return .continue
      seen.modify (·.push key)
      let rest := args.extract (instIndex + 1) args.size
      let saved ← saveState
      try
        -- Generalize the explicit arguments; implicit ones (`{α}` of
        -- `Pure.pure`, after the instance) keep their values. An argument
        -- beyond the operation's own arity (the point `x` of `(f ⊔ g) x`) is
        -- explicit.
        let explicitAt (j : Nat) : Bool :=
          (info.paramInfo[instIndex + 1 + j]?.map (·.binderInfo.isExplicit)).getD true
        let implicitOk := (List.range rest.size).all fun j =>
          explicitAt j ||
            (collectFVars {} rest[j]!).fvarIds.all original.contains
        unless implicitOk do saved.restore; return .continue
        -- The equation for `lhs` over the generalized arguments `xs`.
        let equationOf (lhs : Expr) (xs : Array Expr) : MetaM (Option InstanceUnfolding) := do
          let env ← getEnv
          -- One unfolding step at instance transparency. The unfolded instance
          -- leaves β-redexes in its type and instance arguments.
          let unfoldOnce (e : Expr) : MetaM (Option Expr) := do
            let some e' ← withTransparency .instances <| unfoldDefinition? e | return none
            return some (← Core.betaReduce e')
          -- A renaming: another class operation on the same arguments
          -- (`a * b` at `instHMul` to `Mul.mul a b`).
          let isRenaming (e : Expr) : MetaM Bool := do
            unless (← classOperation? e).isSome do return false
            return e.getAppArgs.extract (e.getAppNumArgs - xs.size) e.getAppNumArgs == xs
          -- Follow renamings to the definition: `a * b` at `MulOpposite`'s
          -- instance is `op (unop b * unop a)` two steps down. A renaming into
          -- another operation (`max a b` to `a ⊔ b`) is kept if nothing more
          -- structural follows. A heterogeneous wrapper needs a second pass
          -- to check that its renaming links two operations in the problem.
          let mut current := lhs
          let mut best : Option Expr := none
          let mut wrapper : Option Expr := none
          for _ in [:4] do
            let some next ← unfoldOnce current | break
            if ← isRenaming next then
              if heterogeneousOperations.contains current.getAppFn.constName! then
                wrapper := some next
              else best := some next
              current := next
            else
              best := some next
              break
          -- Structural results only: a class operation, a constructor
          -- application (`pure b` to `[b]`), or a definition that is not an
          -- implementation by recursion or matching (`Nat.add`).
          let structural (rhs : Expr) : MetaM Bool := match rhs.getAppFn with
            | .const n _ =>
              match env.find? n with
              | some (.ctorInfo _) => pure true
              | some (.defnInfo info) => do
                if (← classOperation? rhs).isSome then pure true
                else pure (info.value.find? fun e => match e with
                  | .const used _ => isAuxRecursor env used || isRecCore env used ||
                      isMatcherCore env used || used == ``WellFounded.fix || used == n
                  | _ => false).isNone
              | _ => pure false
            | _ => pure false
          let checkedAt (lhs rhs : Expr) (xs : Array Expr) (wrapperOnly : Bool) :
              MetaM (Option InstanceUnfolding) := do
            let resultOperation? := (← operationKey? rhs).filter fun key =>
              (collectFVars {} key.1).fvarIds.all original.contains
            if wrapperOnly && resultOperation?.isNone then return none
            let statement ← mkForallFVars xs (← mkEq lhs rhs)
            let proof ← mkLambdaFVars xs (← mkEqRefl lhs)
            unless ← isDefEq (← inferType proof) statement do return none
            return some { statement, proof, resultOperation?, wrapperOnly }
          let checked (rhs : Expr) (wrapperOnly : Bool) := checkedAt lhs rhs xs wrapperOnly
          if let some rhs := best then
            if ← structural rhs then return ← checked rhs false
            -- A pointwise instance (`1 : ι → M` at `Pi.instOne`, `f + g` at
            -- `Pi.instAdd`) unfolds to a function. The prover only meets it
            -- applied, after extensionality: state it at a point,
            -- `(1 : ι → M) i = 1` (`Pi.one_apply`).
            if let .lam name domain body _ := rhs then
              return ← withLocalDeclD name domain fun point => do
                let value := (body.instantiate1 point).headBeta
                unless ← structural value do return none
                checkedAt (mkApp lhs point) value (xs.push point) false
          if (← wrappers.get).size ≥ limit then return none
          let some rhs := wrapper | return none
          checked rhs true
        -- Open a binder for each explicit argument; implicit arguments (`{α}`
        -- of `Pure.pure`, after the instance) keep their values.
        let rec build (j : Nat) (head : Expr) (vars : Array Expr) :
            MetaM (Option InstanceUnfolding) := do
          if h : j < rest.size then
            if explicitAt j then
              let .forallE n d _ _ ← whnf (← inferType head) | return none
              withLocalDeclD n d fun x => build (j + 1) (mkApp head x) (vars.push x)
            else build (j + 1) (mkApp head rest[j]) vars
          else equationOf head vars
        let equation? ← build 0 (mkAppN fn fixed) #[]
        if let some equation := equation? then
          if equation.wrapperOnly then
            wrappers.modify (·.push equation)
          else
            add equation
            if let some key := equation.resultOperation? then
              vocabulary.modify (·.insert key)
      catch _ => saved.restore
      return .continue)
  -- A structural equation can introduce the shared operation later in the
  -- scan, as with self-scalar multiplication unfolding to `Mul.mul`.
  let candidates ← wrappers.get
  let mut statements := (← found.get).foldl (fun seen fact => seen.insert fact.statement)
    ({} : Std.HashSet Expr)
  for equation in candidates do
    if (← found.get).size ≥ limit then break
    let some key := equation.resultOperation? | continue
    unless (← vocabulary.get).contains key ||
        candidates.any (fun other => other.resultOperation? == some key &&
          other.statement != equation.statement) do continue
    unless statements.contains equation.statement do
      add equation
      statements := statements.insert equation.statement
  found.get

/-- `x ∈ (↑p : Set B)` with `↑p = SetLike.coe p` written as `x ∈ p`
(`SetLike.mem_coe`, definitional), everywhere in `e`. -/
private def setLikeMembership (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isAppOfArity ``Membership.mem 5 do return .done e
    let args := e.getAppArgs
    let set := args[3]!
    unless args[1]!.isAppOf `Set && set.isAppOfArity `SetLike.coe 4 do return .done e
    let coeArgs := set.getAppArgs
    -- `SetLike.coe.{u, v} {A : Type u} {B : Type v}`, and the element's
    -- level comes first in `Membership.mem`.
    let levels := set.getAppFn.constLevels!
    let inst := mkAppN (mkConst `SetLike.instMembership levels) coeArgs[:3]
    return .done (mkAppN (mkConst ``Membership.mem levels.reverse)
      #[coeArgs[1]!, coeArgs[0]!, inst, coeArgs[3]!, args[4]!]))

/-- Coercions `⇑(op ā) x` of closed bundled values (`⇑(AddMonoidHom.fst M N) x`)
in `e` reduced definitionally (to `x.1`), with projections as applications
of projection functions. -/
private def reduceCoercions (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isAppOf `DFunLike.coe && e.getAppNumArgs ≥ 6 do return .done e
    let bundled := e.getAppArgs[4]!
    unless bundled.getAppFn.isConst && !bundled.hasLooseBVars do return .done e
    let reduced ← whnfD e
    if reduced == e || reduced.isAppOf `DFunLike.coe then return .done e
    let reduced ← Meta.transform reduced (post := fun e => do
      let .proj structName index value := e | return .done e
      let some field := (getStructureFields (← getEnv) structName)[index]? | return .done e
      return .done (← mkProjection value field))
    if reduced.find? Expr.isProj |>.isSome then return .done e
    return .done reduced)

/-- Unfold the membership `lhs` (`whnf` at default transparency) up to the
first logical connective, or up to a membership in another kind of
collection: `x ∈ ↑s` for a finset `s` stops at `x ∈ s` instead of going on
into multisets and quotients. -/
private def unfoldMembership (lhs : Expr) : MetaM Expr :=
  withTransparency .default <| whnfHeadPred lhs fun e => do
    if e == lhs || !e.isAppOfArity ``Membership.mem 5 then return true
    let inst := e.getAppArgs[2]!
    return inst.isAppOf `Set.instMembership || inst.isAppOf `SetLike.instMembership

/-- *Membership unfolding equations* for opaque sets and set-like
substructures. Their subjects are the set operations (not set variables) of
the facts: the sets of every `x ∈ op ā`, and every other term `op ā` whose
type is `Set α` or carries a `SetLike` instance, such as `mker f = prod ⊥ ⊤`
for additive submonoids, where no membership is written. `x ∈ op ā` unfolds
definitionally (`whnf` at default transparency stops at the first logical
connective) to a formula about the arguments: `x ∈ s ∪ t` to
`x ∈ s ∨ x ∈ t`, `x ∈ sᶜ` to `x ∈ s → False`, `x ∈ Set.univ` to `True`,
`x ∈ mker f` to `f x = 0`; a coerced substructure `x ∈ ↑p` there is written
`x ∈ p`. With sets opaque the prover cannot see that; export
`∀ ā x, (x ∈ op ā) ↔ unfolded`, with the explicit arguments and the element
generalized, proved by `Iff.rfl`. At most `limit` equations. -/
def membershipUnfoldings (sources : Array Source) (limit : Nat := 32) : MetaM (Array Source) := do
  let found ← IO.mkRef (#[] : Array Source)
  let seen ← IO.mkRef (#[] : Array (Expr × Nat))
  -- Per type: the element type when its terms are sets (`α` of `Set α`) or
  -- set-like substructures (`B` of `SetLike A B`).
  let elements ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Expr (Option Expr))
  let original ← getLCtx
  let elementType? (type : Expr) : MetaM (Option Expr) := do
    if let some b := (← elements.get)[type]? then return b
    let b ← try
        let type' ← whnfR type
        if type'.isAppOfArity `Set 1 then pure (some type'.appArg!)
        else if !type'.getAppFn.isConst || !(← getEnv).contains `SetLike then pure none
        else withNewMCtxDepth do
          let u ← decLevel (← getLevel type')
          let v ← mkFreshLevelMVar
          let element ← mkFreshExprMVar (mkSort (.succ v))
          let cls ← instantiateMVars (mkApp2 (mkConst `SetLike [u, v]) type' element)
          let some _ ← synthInstance? cls | pure none
          let element ← instantiateMVars element
          pure (if element.hasExprMVar then none else some element)
      catch _ => pure none
    elements.modify (·.insert type b)
    return b
  -- The membership `x ∈ set` for a set or a set-like term.
  let membership (set x : Expr) : MetaM Expr := mkAppM ``Membership.mem #[set, x]
  let unfold (set : Expr) : MetaM Unit := do
    let .const _ _ := set.getAppFn | return
    -- The operation with its type and instance arguments; the explicit
    -- arguments are generalized.
    let op := set.getAppFn
    let opArgs := set.getAppArgs
    let info ← getFunInfoNArgs op opArgs.size
    -- Explicit type arguments stay fixed (`R` of `spectrum R a`): the
    -- instance arguments mention them, so generalizing them alone would
    -- give an ill-typed statement.
    let explicit ← (List.range opArgs.size).filterM fun i => do
      unless info.paramInfo[i]?.any (·.binderInfo.isExplicit) do return false
      return !(← isType opArgs[i]!)
    let fixedArgs := opArgs.mapIdx fun i a => if explicit.contains i then none else some a
    let pattern := mkAppN op (fixedArgs.filterMap id)
    unless (collectFVars {} pattern).fvarIds.all original.contains do return
    let key := (pattern, opArgs.size)
    if (← seen.get).contains key then return
    seen.modify (·.push key)
    let saved ← saveState
    try
      let domains ← explicit.toArray.mapM fun i => inferType opArgs[i]!
      if domains.any (·.hasAnyFVar (!original.contains ·)) then
        saved.restore; return
      let some elementType ← elementType? (← inferType set) | return
      -- `∀ ys x, x ∈ set' ↔ unfolded`; with `reduce`, the coercions of
      -- closed bundled values in the unfolding reduced as well, and only if
      -- that changes it.
      let equation (ys : Array Expr) (set' : Expr) (reduce : Bool) : MetaM (Option (Expr × Expr)) :=
        withLocalDeclD `x elementType fun x => do
          let lhs ← membership set' x
          -- A coerced substructure: `x ∈ ↑p ↔ x ∈ p` (`SetLike.mem_coe`).
          let rhs ← setLikeMembership
            (← if set.isAppOf `SetLike.coe then pure lhs else unfoldMembership lhs)
          if rhs == lhs || rhs.isAppOf ``Membership.mem && rhs.getAppArgs[3]? == some set' then
            return none
          let rhs ← if reduce then do
              let reduced ← reduceCoercions rhs
              if reduced == rhs then return none
              pure reduced
            else pure rhs
          -- A stuck projection of a generalized argument is no statement
          -- about it the prover can use.
          if rhs.find? (fun e => e.isProj && e.projExpr!.hasAnyFVar (fun v => ys.contains (.fvar v))) |>.isSome then
            return none
          let statement ← mkForallFVars (ys ++ #[x]) (mkApp2 (mkConst ``Iff) lhs rhs)
          let proof ← mkLambdaFVars (ys ++ #[x]) (mkApp (mkConst ``Iff.refl) lhs)
          unless ← isTypeCorrect statement do return none
          unless ← isDefEq (← inferType proof) statement do return none
          return some (statement, proof)
      let general? ← withLocalDecls (domains.mapIdx fun i d => (Name.mkSimple s!"a{i}", .default,
          fun _ => pure d)) fun ys => do
        let mut opArgs' := opArgs
        for (i, y) in explicit.zip ys.toList do opArgs' := opArgs'.set! i y
        equation ys (mkAppN op opArgs') false
      -- The occurrence itself, when its unfolding applies a closed bundled
      -- map: `x ∈ mker (fst M N) ↔ x.1 = 0`, where the general equation has
      -- `a0 x = 0` and nothing says what `fst M N` computes.
      let closed? ← if explicit.isEmpty then pure none else equation #[] set true
      for (statement, proof) in general?.toArray ++ closed?.toArray do
        let index := (← found.get).size
        found.modify (·.push { name := Name.mkSimple s!"membership_unfolding_{index}", statement,
                               proof? := some (← mkExpectedTypeHint proof statement) })
    catch ex =>
      trace[vampire] "membership unfolding of {set} failed: {ex.toMessageData}"
      saved.restore
  for source in sources do
    let _ ← Meta.transform source.statement (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      if e.isAppOfArity ``Membership.mem 5 then
        let args := e.getAppArgs
        -- Also a set behind an abbreviation (`SetRel α β := Set (α × β)`).
        if args[2]!.isAppOf `SetLike.instMembership ||
            (← try pure ((← whnfR args[1]!).isAppOf `Set) catch _ => pure false) then
          unfold args[3]!
        return .continue
      if e.getAppFn.isConst then
        let type? ← try some <$> inferType e catch _ => pure none
        if let some type := type? then
          unless (← isProp type) || type.isForall do
            if (← elementType? type).isSome then unfold e
      return .continue)
  found.get

/-- *Definition equations* for small definitions in the facts that nothing
defines for the prover: an instance or projection unfolding can expose
`Equiv.refl α x` as `id x`, and no fact says what `id` is. For each
constant applied in `facts` (for one that the negated goals `goals` mention,
the unfolding plan's, only at its closed occurrences), a non-recursive definition (not an
instance, projection or class operation) whose unfolding is small, has no
matcher or recursor and is not just a class operation (`Set.Mem s x` is
`x ∈ s`), export `∀ ā, c ā = unfolded` at the occurrence's type and
instance arguments (explicit arguments generalized), proved by `rfl`:
`∀ x, id x = x`, `∀ f g x, (f ∘ g) x = f (g x)`. At most `limit`. -/
def definitionEquations (facts goals : Array Source) (limit : Nat := 16)
    (select : Name → Bool := fun _ => true) :
    MetaM (Array Source) := do
  let env ← getEnv
  let known : Std.HashSet Name := goals.foldl (init := {}) fun set source =>
    source.statement.getUsedConstants.foldl (·.insert ·) set
  let found ← IO.mkRef (#[] : Array Source)
  let seen ← IO.mkRef (#[] : Array (Expr × Nat))
  let original ← getLCtx
  let eligible (name : Name) : MetaM Bool := do
    unless select name do return false
    -- Connectives the IR has as built-ins.
    if name == ``Not || name == ``Ne || name == ``ite || name == ``dite then return false
    let some (.defnInfo info) := env.find? name | return false
    if isInstanceCore env name || (← isProjectionFn name) || isMatcherCore env name ||
        isAuxRecursor env name || (← getReducibilityStatus name) == .irreducible then
      return false
    -- A class operation (`HAdd.hAdd`) is a projection; a structure-valued
    -- definition is unfolded by the instance unfoldings, if at all.
    if info.value.find? (fun e => e.isConstOf name) |>.isSome then return false
    return info.value.approxDepth.toNat ≤ 24
  let equation (e : Expr) : MetaM Unit := do
    let .const name _ := e.getAppFn | return
    unless ← eligible name do return
    let op := e.getAppFn
    let args := e.getAppArgs
    let info ← getFunInfoNArgs op args.size
    -- A definition of the goal is the unfolding plan's: only its closed
    -- occurrences get their equation (`log 0 = if h : 0 = 0 then 0 else …`,
    -- where an instance of `dite_eq_left` states the right side).
    let inGoal := known.contains name
    if inGoal && (e.hasLooseBVars || !(collectFVars {} e).fvarIds.all original.contains) then return
    let explicit ← if inGoal then pure [] else (List.range args.size).filterM fun i => do
      unless info.paramInfo[i]?.any (·.binderInfo.isExplicit) do return false
      return !(← isType args[i]!)
    let pattern := mkAppN op ((args.mapIdx fun i a => if explicit.contains i then none else some a).filterMap id)
    unless (collectFVars {} pattern).fvarIds.all original.contains do return
    -- Keyed by the number of arguments too: `@id α` (a partial application,
    -- which unfolds to a λ) must not hide `@id α x`.
    if pattern.hasLooseBVars || (← seen.get).contains (pattern, args.size) then return
    seen.modify (·.push (pattern, args.size))
    -- A type (`αᵒᵈ`, `Set α`) is no term the prover equates.
    if (← inferType e).isSort then return
    let saved ← saveState
    try
      let domains ← explicit.toArray.mapM fun i => inferType args[i]!
      if domains.any (·.hasAnyFVar (!original.contains ·)) then saved.restore; return
      let result? ← withLocalDecls (domains.mapIdx fun i d => (Name.mkSimple s!"a{i}", .default,
          fun _ => pure d)) fun ys => do
        let mut args' := args
        for (i, y) in explicit.zip ys.toList do args' := args'.set! i y
        let lhs := mkAppN op args'
        let some rhs ← unfoldDefinition? lhs | return none
        let rhs := rhs.headBeta
        let internal (e : Expr) : Bool := match e.getAppFn with
          | .const n _ => isMatcherCore env n || isAuxRecursor env n || isRecCore env n
          | _ => false
        if rhs.isLambda || (rhs.find? internal).isSome then return none
        -- A structure built from functions or proofs (`Equiv.refl α` is
        -- `⟨id, id, _, _⟩`), which reification only abstracts into atoms.
        if rhs.getAppFn.isConst then
          if (← isConstructorApp rhs) then
            if rhs.getAppArgs.any (fun a => a.isLambda) then return none
            for a in rhs.getAppArgs do
              if ← isProof a then return none
        -- A wrapper of an argument (`Set.ofPred p` is `p` at another type,
        -- `Set.Mem s a` is `s a`), which reification writes as the wrapper
        -- again. `id x = x` is kept.
        if ys.contains rhs.getAppFn then
          if rhs.isApp || (← inferType lhs) != (← inferType rhs) then return none
        -- Notation, not a definition: `Set.Mem s x` unfolds to `x ∈ s`.
        if let .const head _ := rhs.getAppFn then
          if let some info ← getProjectionFnInfo? head then
            if info.fromClass then return none
        let statement ← mkForallFVars ys (← mkEq lhs rhs)
        let proof ← mkLambdaFVars ys (← mkEqRefl lhs)
        unless ← isTypeCorrect statement do return none
        unless ← isDefEq (← inferType proof) statement do return none
        return some (statement, proof)
      if let some (statement, proof) := result? then
        let index := (← found.get).size
        found.modify (·.push { name := Name.mkSimple s!"definition_equation_{index}", statement,
                               proof? := some (← mkExpectedTypeHint proof statement) })
    catch _ => saved.restore
  for source in facts do
    -- A generated fact may mention locals of its own construction.
    if source.statement.hasAnyFVar (!original.contains ·) then continue
    try
      let _ ← Meta.transform source.statement (pre := fun e => do
        if (← found.get).size ≥ limit then return .done e
        if e.getAppFn.isConst && e.getAppNumArgs > 0 then
          try equation e catch _ => pure ()
        return .continue)
    catch _ => pure ()
  found.get

/-- The constructor form of a closed value, with Lean's numerals for its
natural-number literals (`Int.negSucc 0`), if it is small. -/
private partial def constructorForm? (e : Expr) (depth : Nat := 3) : MetaM (Option Expr) := do
  if let some n := e.rawNatLit? then return some (mkNatLit n)
  if depth == 0 then return none
  let e ← whnfD e
  if let some n := e.rawNatLit? then return some (mkNatLit n)
  let .const name _ := e.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? name | return none
  let args := e.getAppArgs
  let mut result := mkAppN e.getAppFn (args.extract 0 info.numParams)
  for arg in args.extract info.numParams args.size do
    if ← isProof arg then return none
    let some arg' ← constructorForm? arg (depth - 1) | return none
    result := mkApp result arg'
  return some result

/-- Where an equation of a definition comes from: a theorem, or the
definition itself (`∀ xs, f xs = body`, by `rfl`). -/
inductive EquationSource where
  | theorem (name : Name)
  | definition (name : Name)
  deriving Inhabited

/-- The equation as a proof term with fresh universe metavariables, and its
type. -/
def EquationSource.instantiate : EquationSource → MetaM (Expr × Expr)
  | .theorem name => do
    let c ← mkConstWithFreshMVarLevels name
    return (c, ← inferType c)
  | .definition name => do
    let info ← getConstInfoDefn name
    let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let value := info.value.instantiateLevelParams info.levelParams levels
    let f := mkConst name levels
    lambdaTelescope value fun xs body => do
      let lhs := mkAppN f xs
      return (← mkLambdaFVars xs (← mkEqRefl lhs), ← mkForallFVars xs (← mkEq lhs body))

/-- Lean tags recursive definitions. Keep recursor and fixpoint bodies out of
the raw defining equations too. Read only visible tags in a raced worker:
imported tags are available, and current-file async state must never be awaited. -/
private def recursiveValue (env : Environment) (name : Name) (value : Expr) : Bool :=
  recExt.isTagged env name (asyncMode := .local) ||
    (value.find? fun e => match e with
      | .const used _ =>
        used == name || isRecCore env used ||
          (if env.isImportedConst used then isAuxRecursor env used
           else auxRecExt.isTagged env used (asyncMode := .local)) ||
          used == ``WellFounded.fix ||
          used == ``WellFounded.Nat.fix || used == ``Lean.Order.fix
      | _ => false).isSome

/-- The equations of `name` without generating any theorem: the generated
`name.eq_1 …` if present, else for a non-recursive definition its defining
equation. -/
def existingEquations? (env : Environment) (name : Name) : Option (Array EquationSource) := Id.run do
  let eqn (i : Nat) := name.str s!"eq_{i}"
  if env.contains (eqn 1) then
    let mut found := #[]
    let mut i := 1
    while env.contains (eqn i) && i ≤ 64 do
      found := found.push (.theorem (eqn i))
      i := i + 1
    return some found
  let some (.defnInfo info) := env.find? name | return none
  if recursiveValue env name info.value then return none
  return some #[.definition name]

/-- The *equation closure* of the facts: Lean's equation lemmas
(`getEqnsFor?`) of every definition they apply, instantiated at the
occurrence's type and instance arguments (its explicit arguments stay
quantified): `(Int.ofNat n).neg = Int.negOfNat n`, `(a :: as).head! = a`,
`x.add b.succ = (x.add b).succ`. A class operation at a concrete instance
whose implementation has equations gets the step into it (`-x = Int.neg x`
at `ℤ`), which the instance unfoldings leave out. The equations' own
definitions follow, for `rounds` rounds. Then the constructor forms of the
closed values of inductive types in all of these (`-1 = Int.negSucc 0`,
`(2 : ℕ) = Nat.succ 1`), so that the equations on constructors apply. All are
theorems or `rfl`. At most `limit` facts.

With `propositions`, definitions of propositions (`Monotone f`) get their
equations too, as `↔` (`iff_of_eq`): the `grind` unfolding mode keeps them
folded, and this is what connects them to their unfolded statements.

Without `realize`, no equation theorem is generated: Lean realizes them
lazily, through the environment's task machinery, and waiting for that from
a raced search worker with a single thread (`-j 1`) never returns. Equations
already in the environment are used as they are, and a non-recursive
definition gets its equation `∀ xs, f xs = body` directly, by `rfl`, the
statement of its `eq_1`. Recursive definitions without generated equations
then have none.

With `onlyDefinitions?` the reduced export visits just the definitions
identified in the goal. Instance implementations and closed constructor
values are left for the full pass. -/
def equationClosure (facts : Array Source) (limit : Nat := 128) (rounds : Nat := 3)
    (propositions : Bool := false) (realize : Bool := true)
    (onlyDefinitions? : Option (Array Name) := none) :
    MetaM (Array Source) := do
  let original ← getLCtx
  let found ← IO.mkRef (#[] : Array Source)
  let statements ← IO.mkRef (#[] : Array Expr)
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let eqnsCache ← IO.mkRef ({} : Std.HashMap Name (Option (Array EquationSource)))
  let local_ (e : Expr) : Bool := !e.hasAnyFVar (!original.contains ·)
  let push (kind : String) (statement proof : Expr) : MetaM Unit := do
    if (← statements.get).contains statement then return
    statements.modify (·.push statement)
    let index := (← found.get).size
    found.modify (·.push { name := Name.mkSimple s!"{kind}_{index}", statement,
                           proof? := some (← mkExpectedTypeHint proof statement) })
  let eqnsOf (name : Name) : MetaM (Option (Array EquationSource)) := do
    if let some cached := (← eqnsCache.get)[name]? then return cached
    let env ← getEnv
    let eligible ← do
      if name == ``Not || name == ``Ne || name == ``ite || name == ``dite then pure false
      else match env.find? name with
        | some (.defnInfo _) =>
          pure !(isInstanceCore env name || (← isProjectionFn name) || isMatcherCore env name ||
            isAuxRecursor env name || (← getReducibilityStatus name) == .irreducible)
        | _ => pure false
    let eqns ← if !eligible then pure none
      else if realize then
        pure ((← try getEqnsFor? name catch _ => pure none).map (·.map .theorem))
      else pure (existingEquations? env name)
    eqnsCache.modify (·.insert name eqns)
    return eqns
  -- What the prover cannot use: a panic, or a structure of functions or proofs.
  let junk (rhs : Expr) : MetaM Bool := do
    if (rhs.find? fun e => e.isConstOf ``panicWithPosWithDecl || e.isConstOf ``panicWithPos ||
        e.isConstOf ``panic || e.isConstOf ``panicCore).isSome then return true
    if ← isConstructorApp rhs then
      if rhs.getAppArgs.any (·.isLambda) then return true
      for a in rhs.getAppArgs do
        if ← isProof a then return true
    return false
  -- Abstract the open metavariables of `statement` and `proof` and export.
  let close (kind : String) (statement proof : Expr) : MetaM Unit := do
    let statement ← instantiateMVars statement
    let proof ← instantiateMVars proof
    if statement.hasLevelMVar || proof.hasLevelMVar then return
    let open_ ← getMVarsNoDelayed statement
    let xs := open_.map mkMVar
    let statement ← mkForallFVars xs statement
    let proof ← mkLambdaFVars xs proof
    if statement.hasMVar || proof.hasMVar || !local_ statement then return
    unless ← isTypeCorrect statement do return
    unless ← isDefEq (← inferType proof) statement do return
    push kind statement proof
  -- The occurrence `e` with its explicit non-type arguments open.
  let pattern (e : Expr) (n : Nat) : MetaM Expr := do
    let args := e.getAppArgs.extract 0 n
    let info ← getFunInfoNArgs e.getAppFn n
    let mut result := e.getAppFn
    for h : i in [:args.size] do
      let a := args[i]
      let explicit := info.paramInfo[i]?.any (·.binderInfo.isExplicit)
      result := mkApp result (← if explicit && !(← isType a) then mkFreshExprMVar (← inferType a) else pure a)
    return result
  let equations (e : Expr) : MetaM Unit := do
    let .const name _ := e.getAppFn | return
    let some eqns ← eqnsOf name | return
    for eqn in eqns.extract 0 8 do
      if (← found.get).size ≥ limit then return
      let saved ← saveState
      try
        let (c, eqnType) ← eqn.instantiate
        let (ms, _, type) ← forallMetaTelescopeReducing eqnType
        let some (_, lhs, rhs) := type.eq? | saved.restore; continue
        let n := lhs.getAppNumArgs
        if n > e.getAppNumArgs || lhs.getAppFn.constName? != some name then saved.restore; continue
        let p ← pattern e n
        unless ← withTransparency .instances (isDefEq lhs p) do saved.restore; continue
        if ← junk (← instantiateMVars rhs) then saved.restore; continue
        -- Across a type synonym (`Multiset.ofList = Quot.mk _`): the two
        -- sides' sorts are spelled differently, and translation drops it.
        unless (← instantiateMVars (← inferType lhs)) == (← instantiateMVars (← inferType rhs)) do
          saved.restore; continue
        if propositions && (← isProp lhs) then
          close "equation" (mkIff lhs rhs) (← mkAppM ``iff_of_eq #[(mkAppN c ms).headBeta])
        else
          close "equation" type (mkAppN c ms).headBeta
      catch _ => saved.restore
  -- A class operation at a concrete instance, to its implementation.
  let implementation (e : Expr) : MetaM Unit := do
    let .const op _ := e.getAppFn | return
    let some info ← getProjectionFnInfo? op | return
    unless info.fromClass do return
    let saved ← saveState
    try
      let p ← pattern e e.getAppNumArgs
      let mut current := p
      for _ in [:4] do
        let some next ← unfoldProjInst? current | break
        current := next.headBeta
        let .const head _ := current.getAppFn | break
        if let some info ← getProjectionFnInfo? head then
          if info.fromClass then continue
        break
      let .const head _ := current.getAppFn | saved.restore; return
      if current == p || (← eqnsOf head).isNone then saved.restore; return
      close "implementation" (← mkEq p current) (← mkEqRefl p)
    catch _ => saved.restore
  let scan (statement : Expr) : MetaM Unit := do
    let _ ← Meta.transform statement (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      let .const head _ := e.getAppFn | return .continue
      if let some names := onlyDefinitions? then
        unless names.contains head do return .continue
      -- Once per occurrence shape: the explicit arguments do not matter.
      let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
      let shape := mkAppN e.getAppFn (← e.getAppArgs.mapIdxM fun i a => do
        if info.paramInfo[i]?.any (·.binderInfo.isExplicit) && !(← isType a) then
          return mkConst `_ else return a)
      if !local_ shape || (← seen.get).contains shape then return .continue
      seen.modify (·.insert shape)
      try
        if (← inferType e).isSort then
          unless propositions && (← isProp e) do return .continue
      catch _ => return .continue
      if onlyDefinitions?.isNone then implementation e
      equations e
      return .continue)
  let mut frontier := facts.map (·.statement)
  for _ in [:rounds] do
    let before := (← found.get).size
    for statement in frontier do
      if !local_ statement then continue
      try scan statement catch _ => pure ()
    let now ← found.get
    if now.size == before then break
    frontier := (now.extract before now.size).map (·.statement)
  if onlyDefinitions?.isSome then return ← found.get
  -- The constructor forms of closed values.
  let values ← IO.mkRef (#[] : Array Expr)
  let mentionsSucc ← IO.mkRef false
  for statement in facts.map (·.statement) ++ (← found.get).map (·.statement) do
    if statement.find? (·.isConstOf ``Nat.succ) |>.isSome then mentionsSucc.set true
    Meta.forEachExpr statement fun e => do
      if e.hasFVar || e.hasMVar || e.hasLooseBVars || (← values.get).size ≥ 32 then return
      unless e.isApp || e.isConst || e.isRawNatLit do return
      if (← values.get).contains e then return
      values.modify (·.push e)
  for e in ← values.get do
    if (← found.get).size ≥ limit then break
    let saved ← saveState
    try
      let type ← whnfD (← inferType e)
      let .const typeName _ := type.getAppFn | saved.restore; continue
      let some (.inductInfo _) := (← getEnv).find? typeName | saved.restore; continue
      if ← isProp type then saved.restore; continue
      -- An instance's value is no data the prover reasons about.
      if (← isClass? type).isSome then saved.restore; continue
      -- A natural number, as the successor of its predecessor.
      let value? ← if typeName == ``Nat then
          match e.rawNatLit? <|> e.nat? with
          | some (n + 1) =>
            if (← mentionsSucc.get) && n < 32 then pure (some (mkApp (mkConst ``Nat.succ) (mkNatLit n)))
            else pure none
          | _ => pure none
        else if (← isConstructorApp e) then pure none
        else
          let budget : Nat := 2000 * 1000
          let now ← IO.getNumHeartbeats
          tryCatchRuntimeEx
            (withTheReader Core.Context ({ · with maxHeartbeats := budget, initHeartbeats := now })
              (constructorForm? e))
            fun _ => pure none
      let some value := value? | saved.restore; continue
      if value == e then saved.restore; continue
      let statement ← mkEq e value
      unless ← isDefEq (← inferType (← mkEqRefl e)) statement do saved.restore; continue
      push "constructor_form" statement (← mkEqRefl e)
    catch _ => saved.restore
  found.get

/-- Whether two instances of the same class at differently spelled types are
equal at default transparency, within a small budget: an instance
transported along a type synonym (`Colex.instAdd α inst : Add (Colex α)` and
`inst : Add α`), which instance transparency does not unfold. -/
private def transported (r e : Expr) : MetaM Bool := do
  let (tr, te) := (← inferType r, ← inferType e)
  if tr == te || tr.getAppFn.constName? != te.getAppFn.constName? then return false
  let check : MetaM Bool := withNewMCtxDepth <| withTransparency .default do
    return (← isDefEq tr te) && (← isDefEq r e)
  let budget : Nat := 20000 * 1000
  let now ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context ({ · with maxHeartbeats := budget, initHeartbeats := now }) check)
    fun _ => pure false

/-- Replace closed instance terms by the first definitionally equal one met
(at instance transparency, or along a type synonym: `transported`), in
statement order. -/
def canonicalize (sources : Array Source) : MetaM (Array Source) := do
  let representatives ← IO.mkRef (#[] : Array Expr)
  let isInstance ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Expr Bool)
  let rec visit (e : Expr) : MetaM Expr := do
    -- Local instances (free variables of class type) take part as well:
    -- `Colex.instAdd α inst` and `inst` are one instance.
    if !e.hasLooseBVars && !e.hasMVar && (e.isApp || e.isConst || e.isFVar) then
      let known? := (← isInstance.get)[e]?
      let instance_ ← match known? with
        | some b => pure b
        | none =>
          let b ← try pure (← isClass? (← inferType e)).isSome catch _ => pure false
          isInstance.modify (·.insert e b)
          pure b
      if instance_ then
        for r in ← representatives.get do
          if r == e then return e
          if ← withNewMCtxDepth <| withTransparency .instances (isDefEq r e) then return r
          if ← transported r e then return r
        representatives.modify (·.push e)
        return e
    match e with
    | .app f a => return mkApp (← visit f) (← visit a)
    | .lam n d b bi => return .lam n (← visit d) (← visit b) bi
    | .forallE n d b bi => return .forallE n (← visit d) (← visit b) bi
    | .letE n t v b nd => return .letE n (← visit t) (← visit v) (← visit b) nd
    | .mdata m e => return .mdata m (← visit e)
    | .proj s i e => return .proj s i (← visit e)
    | e => return e
  sources.mapM fun source => do
    let statement ← visit source.statement
    return { source with statement }

/-! ## Binders the IR cannot quantify over -/

/-- Whether `type` is a `Decidable` family: `Decidable p`, `DecidableEq α`,
`DecidablePred p`, `(a b : α) → Decidable (r a b)`. -/
private def isDecidableFamily (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => return (← whnfR body).isAppOf ``Decidable

/-- Whether a binder of this type ranges over types or type families
(`α : Sort u`, `β : α → Sort v`), not over propositions or predicates. -/
private def isTypeLike (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => return body.isSort && !body.isProp

/-- The indices of a statement's leading binders that the IR cannot quantify
over: a type family (`β : α → Sort v`), and any binder other than a proof
whose type mentions an earlier binder that is not a type parameter
(`[OrderTop α]` after `[LE α]`, `[Decidable p]` after `p : Prop`,
`P : RingPreordering F (Field.toCommRing F inst)` after `[inst : Field F]`). Reified,
such a binder makes the rest of the statement one opaque atom. -/
def unrepresentableBinders (statement : Expr) : MetaM (Array Nat) :=
  forallTelescope statement fun xs _ => do
    -- With instance-erased sorts (on the equations path), a sort depends on
    -- instances only through erased arguments: `[MulAction G α]` after
    -- `[Group G]` is the sort `MulAction(G, α)`.
    let options ← getOptions
    let erase := vampire.irEraseInstanceSorts.get options &&
      vampire.irInstanceMode.get options == "equations"
    let mut others : Array FVarId := #[]
    let mut instanceBinders : Array FVarId := #[]
    let mut result := #[]
    for h : i in [:xs.size] do
      let x := xs[i]
      let type ← inferType x
      if type.isSort && !type.isProp then continue
      if ← isTypeLike type then
        result := result.push i
      else if !(← isProp type) && type.hasAnyFVar others.contains then
        -- A sort depending on a term (`P : RingPreordering F (toCommRing inst)`),
        -- unless the term is an instance and instances are erased.
        unless erase && (← isClass? type).isSome &&
            !type.hasAnyFVar (fun y => others.contains y && !instanceBinders.contains y) do
          result := result.push i
      if (← isClass? type).isSome then instanceBinders := instanceBinders.push x.fvarId!
      others := others.push x.fvarId!
    -- A proof binder that the statement uses (`WithTop.instMonoidWithZero α
    -- inst₁ inst₂ inst₃` with `inst₂ : NoZeroDivisors α (… inst₁)`), with a
    -- type depending on an earlier term binder: a variable over its proofs
    -- would have a sort depending on a term.
    let body ← instantiateForall statement xs
    for h : i in [:xs.size] do
      if result.contains i then continue
      let type ← inferType xs[i]
      unless ← isProp type do continue
      unless type.hasAnyFVar (fun id => others.contains id && (xs.idxOf? (.fvar id)).any (· < i)) do
        continue
      let id := xs[i].fvarId!
      let used ← (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar id
      if used || body.containsFVar id then result := result.push i
    -- An instance binder that the type of an argument in the statement
    -- depends on (`⊥ : Ideal α inst` in `Ideal.IsPrime ⊥`): the application
    -- would be packed into an atom over the instance.
    let instances ← (List.range xs.size).filterM fun i => do
      return !result.contains i && (← isClass? (← inferType xs[i]!)).isSome
    if instances.isEmpty || erase then return result.qsort (· < ·)
    let ids := instances.map (xs[·]!.fvarId!)
    let found ← IO.mkRef (#[] : Array FVarId)
    let budget ← IO.mkRef (2000 : Nat)
    let visit (e : Expr) : MetaM Unit := Meta.forEachExpr e fun e => do
      if (← budget.get) == 0 || !e.isApp || e.hasLooseBVars then return
      budget.modify (· - 1)
      let arg := e.appArg!
      let type ← try inferType arg catch _ => return
      unless ids.any type.containsFVar do return
      if (← isProp type) || type.isSort || (← isClass? type).isSome then return
      if ← try isProof arg catch _ => pure true then return
      for id in ids do
        if type.containsFVar id && !(← found.get).contains id then found.modify (·.push id)
    for x in xs do visit (← inferType x)
    visit (← instantiateForall statement xs)
    let found ← found.get
    let extra := instances.filter fun i => found.contains xs[i]!.fvarId!
    return (result ++ extra.toArray).qsort (· < ·)

/-- `fun ȳ => Classical.propDecidable q` for a `Decidable` family
`∀ ȳ, Decidable q`. -/
private def classicalDecidable (type : Expr) : MetaM Expr :=
  forallTelescopeReducing type fun ys body => do
    let body ← whnfR body
    unless body.isAppOf ``Decidable do throwError "not a Decidable family: {type}"
    mkLambdaFVars ys (mkApp (mkConst ``Classical.propDecidable) body.appArg!)

/-- Instantiate the first `n` binders of a source: binder `i` with
`values[i]` if given; otherwise an instance binder with a synthesized
instance, an unrepresentable `Decidable` binder (index in `classical`) with
the classical instance, and any other binder stays quantified. -/
private partial def instantiateBinders (source : Source) (levelParams : List Name) (levels : List Level)
    (n : Nat) (values : Array (Option Expr)) (classical : Array Nat)
    (sections : Array Nat := #[]) : MetaM (Option Source) := do
  let statement := source.statement.instantiateLevelParams levelParams levels
  let proof? := source.proof?.map (·.instantiateLevelParams levelParams levels)
  let rec go (i : Nat) (type : Expr) (args locals : Array Expr) : MetaM (Option Source) := do
    if i == n then
      -- Beta-reduce the binder types too: `β := fun _ => γ` leaves
      -- `(fun _ => γ) a` in them.
      let statement ← Core.betaReduce (← instantiateMVars (← mkForallFVars locals type))
      if statement.hasMVar then return none
      let proof? ← proof?.mapM fun proof => do
        instantiateMVars (← mkLambdaFVars locals (mkAppN proof args))
      return some { source with statement, proof? }
    let .forallE name domain body bi := type.consumeMData | return none
    let given ← if sections.contains i then
      let .forallE _ _ codomain _ ← Core.betaReduce domain | pure ((values[i]?).bind id)
      let guardable := match codomain.consumeMData with
        | .app family (.bvar 0) => !family.hasLooseBVars
        | _ => !codomain.hasLooseBVars
      pure <| if guardable then none else (values[i]?).bind id
    else pure ((values[i]?).bind id)
    if let some v := given then
      unless ← isDefEq (← inferType v) domain do return none
      -- Matching a projection can introduce a constructor by eta expansion.
      -- Its result type alone does not check the types of its fields.
      unless v.isFVar || v.isConst || v.isSort do check v
    let value? ← if given.isSome then pure given
      else if (← isClass? domain).isNone then pure none
      else match ← (try synthInstance? domain catch _ => pure none) with
        | some v => pure (some v)
        | none =>
          if classical.contains i && (← isDecidableFamily domain) then
            pure (some (← classicalDecidable domain))
          else pure none
    if let some v := value? then
      go (i + 1) (body.instantiate1 v) (args.push v) locals
    else
      withLocalDecl name bi domain fun x =>
        go (i + 1) (body.instantiate1 x) (args.push x) (locals.push x)
  go 0 statement #[] #[]

/-- The applications in `sources` with a constant head and no loose bound
variables, visited in source and expression order. -/
private def sourceApplications (sources : Array Source) : Array Expr := Id.run do
  let mut found := #[]
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut stack := sources.toList.map (·.statement)
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    match e with
    | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. => pure ()
    | _ => continue
    let node : ExprStructEq := ⟨e⟩
    if visited.contains node then continue
    visited := visited.insert node
    match e with
    | .app .. =>
      if e.getAppFn.isConst && !e.hasMVar then
        -- An application with bound variables contributes its longest closed
        -- prefix (`@Nat.find p inst` of `@Nat.find p inst h` under `∀ h`).
        let args := e.getAppArgs
        let closed := (args.toList.takeWhile (!·.hasLooseBVars)).length
        let candidate := if closed == args.size then e else mkAppN e.getAppFn (args.extract 0 closed)
        if closed > 0 && !candidate.hasLooseBVars then
          found := found.push candidate
      stack := e.getAppFn :: e.getAppArgs.toList ++ stack
    | .lam _ d b _ | .forallE _ d b _ => stack := d :: b :: stack
    | .letE _ t v b _ => stack := t :: v :: b :: stack
    | .mdata _ e | .proj _ _ e => stack := e :: stack
    | _ => pure ()
  return found

/-- Patterns in `body` for the binder metavariables `vars`: each application
with a constant head, cut after its last argument that mentions one of them. -/
private partial def binderPatterns (body : Expr) (vars : Array Expr) : Array Expr := Id.run do
  let ids := vars.filterMap fun v => if let .mvar m := v then some m else none
  let mentions (e : Expr) := (e.find? fun s => match s with | .mvar m => ids.contains m | _ => false).isSome
  let mut found := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut stack := [body]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    match e with
    | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. => pure ()
    | _ => continue
    let node : ExprStructEq := ⟨e⟩
    if visited.contains node then continue
    visited := visited.insert node
    match e with
    | .app .. =>
      let args := e.getAppArgs
      if e.getAppFn.isConst then
        if let some j := (List.range args.size).reverse.find? (mentions args[·]!) then
          let p := mkAppN e.getAppFn (args.extract 0 (j + 1))
          if !p.hasLooseBVars && !seen.contains p then
            found := found.push p
            seen := seen.insert p
      stack := e.getAppFn :: args.toList ++ stack
    | .lam _ d b _ | .forallE _ d b _ => stack := d :: b :: stack
    | .letE _ t v b _ => stack := t :: v :: b :: stack
    | .mdata _ e | .proj _ _ e => stack := e :: stack
    | _ => pure ()
  return found

/-- Assignments of a source's first `n` binders (and its level parameters)
that make its patterns meet the problem's applications `ground`, combining
the patterns one after the other (each matched or skipped, matched first, so
that the most specific assignments come first). The binders ranging over
types must be assigned; the others may stay open (`none`). -/
private partial def binderMatches (source : Source) (levelParams : List Name) (n : Nat)
    (ground : Name → Array Expr) (limit : Nat) (delta? : Option (Name → Array Expr) := none)
    (excluded : Array (List Level × Array (Option Expr)) := #[]) :
    MetaM (Array (List Level × Array (Option Expr))) := do
  let levelMVars ← levelParams.mapM fun _ => mkFreshLevelMVar
  let statement := source.statement.instantiateLevelParams levelParams levelMVars
  let (vars, _, body) ← forallMetaBoundedTelescope statement n
  let required ← vars.filterM fun v => do isTypeLike (← inferType v)
  -- Proof binders are not matched (a proof in the problem may state its
  -- proposition differently); left open, they stay quantified.
  let patterns := binderPatterns body (← vars.filterM fun v => return !(← isProof v))
  let found ← IO.mkRef #[]
  let attempts ← IO.mkRef (256 : Nat)
  let steps ← IO.mkRef (4096 : Nat)
  let env ← getEnv
  let isInductive (name : Name) : Bool :=
    match env.find? name with
    | some (.inductInfo _) => true
    | _ => false
  let rigidMismatch (lhs rhs : Expr) : Bool :=
    match lhs, rhs with
    | .lit l, .lit r => l != r
    | _, _ =>
      match lhs.getAppFn.constName?, rhs.getAppFn.constName? with
      | some l, some r => l != r && isInductive l && isInductive r
      | _, _ => false
  -- The number of matches the current search may reach (see the seeds below).
  let cap ← IO.mkRef limit
  let matchPrefix (pattern g : Expr) (m : Nat) : MetaM Bool := do
    let fn := pattern.getAppFn
    let lhs := pattern.getAppArgs.extract 0 m
    let rhs := g.getAppArgs.extract 0 m
    if delta?.isSome && isInductive fn.constName! &&
        m.any (fun i _ => rigidMismatch lhs[i]! rhs[i]!) then return false
    try
      withTransparency .instances
        (isDefEq (mkAppN fn lhs) (mkAppN fn rhs))
    catch ex => if ex.isInterrupt then throw ex else pure false
  let matchApplication (pattern g : Expr) : MetaM Bool := do
    if (← attempts.get) == 0 then return false
    -- A ground application can be the closed prefix of an application
    -- to bound variables. Only compare the arguments that both have.
    let m := min pattern.getAppNumArgs g.getAppNumArgs
    if m == 0 then return false
    attempts.modify (· - 1)
    let saved ← saveState
    if ← matchPrefix pattern g m then return true
    saved.restore
    -- If the term arguments differ, the prefix may still determine type
    -- binders while leaving the term binders quantified.
    let pending ← required.filterM fun v => return (← instantiateMVars v).hasMVar
    let pendingIds := pending.filterMap fun v => if let .mvar m := v then some m else none
    let args ← pattern.getAppArgs.extract 0 m |>.mapM instantiateMVars
    let mentionsRequired (e : Expr) :=
      (e.find? fun s => match s with | .mvar m => pendingIds.contains m | _ => false).isSome
    if let some j := (List.range m).reverse.find? (mentionsRequired args[·]!) then
      if j + 1 < m && (← attempts.get) > 0 then
        attempts.modify (· - 1)
        return ← matchPrefix pattern g (j + 1)
    return false
  let rec search (i : Nat) (matched : Bool) : MetaM Unit := do
    if (← found.get).size ≥ (← cap.get) || (← attempts.get) == 0 || (← steps.get) == 0 then return
    steps.modify (· - 1)
    -- At the end of the patterns: the most specific matches come first.
    if i ≥ patterns.size then
      unless matched && (← required.allM fun v => return !(← instantiateMVars v).hasMVar) do return
      let values ← vars.mapM fun v => do
        let v ← instantiateMVars v
        return if v.hasMVar then none else some v
      let levels ← (levelMVars.zip levelParams).mapM fun (l, u) => do
        let l ← instantiateLevelMVars l
        return if l.hasMVar then Level.param u else l
      unless excluded.contains (levels, values) || (← found.get).contains (levels, values) do
        found.modify (·.push (levels, values))
      return
    let pattern ← instantiateMVars patterns[i]!
    -- In a seeded search a fully assigned pattern cannot extend the
    -- substitution. Its match branch would repeat the skip branch.
    if delta?.isSome && matched && !pattern.hasMVar then
      return ← search (i + 1) matched
    for g in ground pattern.getAppFn.constName! do
      if (← found.get).size ≥ (← cap.get) || (← attempts.get) == 0 || (← steps.get) == 0 then break
      let saved ← saveState
      if ← matchApplication pattern g then search (i + 1) true
      saved.restore
    search (i + 1) matched
  if let some delta := delta? then
    -- Every retry must use a new application. Join it against the entire
    -- current pool, reserving room for more seeds when a seed branches.
    let seeds := patterns.flatMap fun p => (delta p.getAppFn.constName!).map (p, ·)
    let share := max 1 (limit / seeds.size)
    let mut seenSeeds : Std.HashSet (Array Expr × List Level) := {}
    for (pattern, g) in seeds do
      if (← found.get).size ≥ limit || (← attempts.get) == 0 || (← steps.get) == 0 then break
      let saved ← saveState
      if ← matchApplication pattern g then
        let key := (← vars.mapM instantiateMVars, ← levelMVars.mapM instantiateLevelMVars)
        -- Different applications can seed the same assignment. Join
        -- their common assignment against the ground pool only once.
        unless seenSeeds.contains key do
          seenSeeds := seenSeeds.insert key
          cap.set (min limit ((← found.get).size + share))
          search 0 true
      saved.restore
    return ← found.get
  -- Seeds: the distinct assignments of the type binders that single
  -- pattern matches make. The search is depth first under one budget, so
  -- the first ground application it meets (usually the goal's) would use it
  -- up: a hypothesis about another type (`h ∈ myStab H b` next to a goal
  -- about `G`) would get no instance. Each seed is searched on its own, with
  -- its own budget and a fair share of `limit`, before the unseeded search.
  let mut seeds : Array (Nat × Expr) := #[]
  let mut seen : Array (Array (Option Expr)) := #[]
  -- This pass finds assignments of type binders. A premise whose
  -- unsupported binders only range over terms has no such seeds.
  unless required.isEmpty do
    for i in [:patterns.size] do
      let pattern := patterns[i]!
      let fn := pattern.getAppFn
      let k := pattern.getAppNumArgs
      for g in ground fn.constName! do
        if seeds.size ≥ limit then break
        let m := min k g.getAppNumArgs
        if m == 0 then continue
        let saved ← saveState
        if ← matchPrefix pattern g m then
          let values ← required.mapM fun v => do
            let v ← instantiateMVars v
            return if v.hasMVar then none else some v
          if values.any Option.isSome && !seen.contains values then
            seen := seen.push values
            seeds := seeds.push (i, g)
        saved.restore
  if seeds.size > 1 then
    let share := max 1 (limit / seeds.size)
    for (i, g) in seeds do
      if (← found.get).size ≥ limit then break
      let pattern := patterns[i]!
      let m := min pattern.getAppNumArgs g.getAppNumArgs
      let saved ← saveState
      if ← matchPrefix pattern g m then
        attempts.set 256
        steps.set 4096
        cap.set (min limit ((← found.get).size + share))
        search 0 false
      saved.restore
  attempts.set 256
  steps.set 4096
  cap.set limit
  search 0 false
  found.get

private structure GroundingPlan where
  unrepresentable : Array Nat
  numBinders : Nat
  levelParams : List Name
  sections : Array Nat

private def groundingPlan? (source : Source) (fixedLevels : List Name) :
    MetaM (Option GroundingPlan) := do
  if source.role != .axiom then return none
  let unrepresentable ← try unrepresentableBinders source.statement catch _ => pure #[]
  if unrepresentable.isEmpty then return none
  -- Up to the last binder over a class or a type: instance terms in the
  -- statement may mention every instance binder.
  let guardedSections := vampire.irGuardedSections.get (← getOptions)
  let (numBinders, sections) ← forallTelescope source.statement fun xs _ => do
    let mut n := unrepresentable.back! + 1
    let mut sections := #[]
    for h : i in [:xs.size] do
      let type ← inferType xs[i]
      if (← isTypeLike type) || (← isClass? type).isSome then n := max n (i + 1)
      if guardedSections then
        if let .forallE _ _ (.app family (.bvar 0)) _ := type.consumeMData then
          if !family.hasLooseBVars then sections := sections.push i
    return (n, sections)
  let levelParams := (collectLevelParams {} source.statement).params.toList.filter
    (!fixedLevels.contains ·)
  return some {unrepresentable, numBinders, levelParams, sections}

private abbrev GroundingAssignment := List Level × Array (Option Expr)

private structure GroundingBatch where
  facts : Array Source := #[]
  assignments : Array GroundingAssignment := #[]
  accepted : Nat := 0
  deriving Inhabited

/-- Add representable instances of a premise, optionally requiring new
applications to seed the matches. -/
private def groundOne (source : Source) (plan : GroundingPlan) (limit : Nat)
    (ground : Name → Array Expr) (delta? : Option (Name → Array Expr) := none)
    (existing : GroundingBatch := {}) : MetaM GroundingBatch := do
  let {unrepresentable, numBinders, levelParams, sections} := plan
  let start ← if ← isTracingEnabledFor `vampire then IO.getNumHeartbeats else pure 0
  let matchLimit := limit - existing.accepted
  let saved ← saveState
  let insts ← try binderMatches source levelParams numBinders ground matchLimit delta? existing.assignments
    catch ex => if ex.isInterrupt then throw ex else pure #[]
  saved.restore
  let candidates := if delta?.isSome then insts else insts.push (levelParams.map Level.param, #[])
  let mut found : Array Source := #[]
  let mut accepted := 0
  for (levels, values) in candidates do
    let before := found.size
    -- Matching a family through an observed function also assigns that
    -- function. Keep the specific instance and try the more general form
    -- when the now-known family can be encoded as a guarded section.
    let variants := if sections.any (fun i => (values[i]?.bind id).isSome)
      then #[#[], sections]
      else #[#[]]
    for keep in variants do
      let saved ← saveState
      let instance? ← try instantiateBinders source levelParams levels numBinders values unrepresentable keep
        catch ex => if ex.isInterrupt then throw ex else pure none
      let some instance_ := instance? | saved.restore; continue
      unless (← unrepresentableBinders instance_.statement).isEmpty do
        saved.restore
        continue
      if existing.facts.any (·.statement == instance_.statement) || found.any (·.statement == instance_.statement) then
        saved.restore
      else
        let index := existing.facts.size + found.size
        found := found.push {instance_ with name := source.name.appendIndexAfter index}
    if found.size > before then accepted := accepted + 1
  trace[vampire] "IR unrepresentable binders {unrepresentable} of {source.name}: {found.size} instance(s), retry={delta?.isSome}, heartbeats={(← IO.getNumHeartbeats) - start}"
  return {facts := found, assignments := insts, accepted}

private structure ApplicationIndex where
  byHead : Std.HashMap Name (Array Expr) := {}
  seen : Std.HashSet Expr := {}

private def ApplicationIndex.getD (index : ApplicationIndex) (name : Name) (fallback : Array Expr) :
    Array Expr :=
  index.byHead.getD name fallback

private def ApplicationIndex.add (index : ApplicationIndex) (applications : Array Expr) :
    ApplicationIndex × Array Expr := Id.run do
  let mut byHead := index.byHead
  let mut seen := index.seen
  let mut fresh := #[]
  for app in applications do
    unless seen.contains app do
      let name := app.getAppFn.constName!
      byHead := byHead.insert name ((byHead.getD name #[]).push app)
      seen := seen.insert app
      fresh := fresh.push app
  return ({byHead, seen}, fresh)

/-- Specialize selected binders against applications observed in the checked export. -/
def specializeAgainst (source : Source) (observations : Array Source) (fixedLevels : List Name)
    (limit : Nat := 2) : MetaM (Array Source) := do
  if let some plan ← groundingPlan? source fixedLevels then
    let index := (ApplicationIndex.add {} (sourceApplications observations)).1
    return (← groundOne source plan limit (index.getD · #[])).facts
  let kinds ← leadingBinders source.statement
  unless kinds.any id do return #[]
  let ground ← groundPrefixes observations
  let levelParams := (collectLevelParams {} source.statement).params.toList.filter (!fixedLevels.contains ·)
  let attempts ← withoutModifyingState <|
    instantiations source levelParams kinds ground limit
  attempts.filterMapM (instantiate source levelParams kinds)

private def finishGrounding (sources : Array Source) (results : Array (Array Source)) :
    Array Source :=
  (sources.zip results).flatMap fun (source, found) => if found.isEmpty then #[source] else found

/-- The original comparison pass. The second sweep only retries premises
without instances, and its results do not seed other premises. -/
private def groundTwoPasses (sources : Array Source) (fixedLevels : List Name) (limit : Nat) :
    MetaM (Array Source) := do
  let plans ← sources.mapM (groundingPlan? · fixedLevels)
  let mut ground := (ApplicationIndex.add {} (sourceApplications sources)).1
  let mut results := #[]
  let mut tries : Nat := 0
  for (source, plan) in sources.zip plans do
    let some plan := plan | results := results.push #[]; continue
    let found := (← groundOne source plan limit (ground.getD · #[])).facts
    tries := tries + 1
    ground := (ApplicationIndex.add ground (sourceApplications found)).1
    results := results.push found
  for (source, index) in sources.zipIdx do
    unless results[index]!.isEmpty do continue
    let some plan := plans[index]! | continue
    let found := (← groundOne source plan limit (ground.getD · #[])).facts
    tries := tries + 1
    results := results.set! index found
  trace[vampire] "IR grounding current: attempts={tries} instances={results.foldl (· + ·.size) 0}"
  return finishGrounding sources results

private def groundingHeads (source : Source) (plan : GroundingPlan) : MetaM (Array Name) := do
  let saved ← saveState
  try
    let (vars, _, body) ← forallMetaBoundedTelescope source.statement plan.numBinders
    let patterns := binderPatterns body (← vars.filterM fun v => return !(← isProof v))
    return patterns.foldl (fun heads p =>
      let head := p.getAppFn.constName!
      if heads.contains head then heads else heads.push head) #[]
  finally
    saved.restore

private def publishApplications (subscribers : Std.HashMap Name (Array Nat))
    (fresh : Array Expr) (eligible : Nat → Bool)
    (pending : Std.HashMap Nat (Array Expr)) (queue : Array Nat) :
    Std.HashMap Nat (Array Expr) × Array Nat := Id.run do
  let mut pending := pending
  let mut queue := queue
  for app in fresh do
    for index in subscribers.getD app.getAppFn.constName! #[] do
      unless eligible index do continue
      if let some apps := pending[index]? then
        pending := pending.insert index (apps.push app)
      else
        pending := pending.insert index #[app]
        queue := queue.push index
  return (pending, queue)

private def groundWorklist (sources : Array Source) (fixedLevels : List Name) (limit retries : Nat) :
    MetaM (Array Source) := do
  let plans ← sources.mapM (groundingPlan? · fixedLevels)
  if plans.all Option.isNone then return sources
  let mut subscribers : Std.HashMap Name (Array Nat) := {}
  for (source, index) in sources.zipIdx do
    let some plan := plans[index]! | continue
    for head in (← try groundingHeads source plan
        catch ex => if ex.isInterrupt then throw ex else pure #[]) do
      subscribers := subscribers.insert head ((subscribers.getD head #[]).push index)
  let mut ground := (ApplicationIndex.add {} (sourceApplications sources)).1
  let mut results : Array GroundingBatch := Array.replicate sources.size {}
  let mut pending := {}
  let mut queue := #[]
  let mut tries := 0
  let mut newApplications := 0
  -- The initial sweep sees the original input plus every instance emitted
  -- so far. Only premises already visited need a separate wake-up.
  for (source, index) in sources.zipIdx do
    let some plan := plans[index]! | continue
    let found ← groundOne source plan limit (ground.getD · #[])
    tries := tries + 1
    results := results.set! index found
    let (next, fresh) := ApplicationIndex.add ground (sourceApplications found.facts)
    ground := next
    newApplications := newApplications + fresh.size
    let (nextPending, nextQueue) := publishApplications subscribers fresh
      (fun target => target ≤ index && results[target]!.accepted < limit) pending queue
    pending := nextPending
    queue := nextQueue
  let mut cursor := 0
  let mut revisits := 0
  while cursor < queue.size && revisits < retries do
    let index := queue[cursor]!
    cursor := cursor + 1
    let delta := (ApplicationIndex.add {} (pending.getD index #[])).1
    pending := pending.erase index
    let some plan := plans[index]! | continue
    let existing := results[index]!
    if existing.accepted ≥ limit then continue
    let found ← groundOne sources[index]! plan limit
      (ground.getD · #[]) (some (delta.getD · #[])) existing
    revisits := revisits + 1
    results := results.set! index {
      facts := existing.facts ++ found.facts
      assignments := existing.assignments ++ found.assignments
      accepted := existing.accepted + found.accepted }
    let (next, fresh) := ApplicationIndex.add ground (sourceApplications found.facts)
    ground := next
    newApplications := newApplications + fresh.size
    let (nextPending, nextQueue) := publishApplications subscribers fresh
      (fun target => results[target]!.accepted < limit) pending queue
    pending := nextPending
    queue := nextQueue
  trace[vampire] "IR grounding worklist: attempts={tries + revisits} revisits={revisits} instances={results.foldl (· + ·.facts.size) 0} newApplications={newApplications} pending={queue.size - cursor}"
  return finishGrounding sources (results.map (·.facts))

/-- Replace each premise with leading binders the IR cannot quantify over
(`unrepresentableBinders`) by instances in which it can: its binders up to the
last such one are matched against the problem's applications of the same
constants (`binderMatches`). New instances can wake up earlier premises.
Binders left open by a match stay quantified. A premise
with unrepresentable `Decidable` binders also gets the variant with classical
instances, which is equivalent (`Decidable` is a subsingleton) and keeps it
general for `ite` and `dite`. A premise without any representable instance is
kept as it is (at most `limit` matches per premise). -/
def groundUnrepresentable (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8)
    (mode : String := "worklist") : MetaM (Array Source) := do
  match mode with
  | "worklist" =>
    groundWorklist sources fixedLevels limit (vampire.irGroundingRetryLimit.get (← getOptions))
  | "current" => groundTwoPasses sources fixedLevels limit
  | "extra" => groundTwoPasses (← groundTwoPasses sources fixedLevels limit) fixedLevels limit
  | _ => throwError "invalid vampire.irGroundingMode '{mode}' (expected worklist, current, or extra)"

/-- Move the type binders of a premise's leading `∀` prefix to its front:
`∀ {c : Prop} {α : Sort u} (t : α), …` becomes `∀ {α} {c} (t : α), …`, so
that `α` is a type parameter of the fact rather than a quantifier over types
inside it (which the rank-1 IR cannot express). Instance binders that only
depend on type binders follow them. A type binder's own type (`Sort u`)
mentions no other binder, so the reordering is always possible; the proof is
applied in the original order. -/
def hoistTypeBinders (source : Source) : MetaM Source := do
  let some proof := source.proof? | return source
  forallTelescope source.statement fun xs body => do
    let isType (x : Expr) : MetaM Bool := do
      return match ← inferType x with
        | .sort l => l.normalize != .zero
        | _ => false
    let types ← xs.filterM isType
    -- Then the instance binders that only depend on those (and on earlier
    -- such instances): `∀ {α} {a b : α} [Preorder α] [Zero α], …` of
    -- `LT.lt.pos` becomes `∀ {α} [Preorder α] [Zero α] {a b : α}, …`, so
    -- that monomorphization synthesizes them like leading instance binders.
    let mut hoisted := types
    for x in xs do
      if hoisted.contains x then continue
      let type ← inferType x
      unless (← isClass? type).isSome do continue
      if type.hasAnyFVar (fun id => xs.contains (.fvar id) && !hoisted.contains (.fvar id)) then continue
      hoisted := hoisted.push x
    let others := xs.filter (!hoisted.contains ·)
    let order := hoisted ++ others
    -- Already in order: every type binder precedes every other binder.
    if order == xs then return source
    let statement ← mkForallFVars order body
    let proof ← mkLambdaFVars order (mkAppN proof xs)
    unless ← isDefEq (← inferType proof) statement do return source
    return { source with statement, proof? := some proof }

/-- The closed subterms of `e` outside binders, outermost first. -/
private partial def openSubterms (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut stack := [e]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    if e.hasLooseBVars then continue
    if (e.isApp || e.isConst || e.isFVar) && !found.contains e then found := found.push e
    match e with
    | .app f a => stack := stack ++ [f, a]
    | .mdata _ e => stack := stack ++ [e]
    | _ => pure ()
  return found

/-- *Motive instances*: a premise that concludes `P t` for one of its
predicate binders `P : α → Prop` (`abs_by_cases : P a → P (-a) → P |a|`,
eliminators and case splits), instantiated with the motive of the goal: for a
subterm `s` of the goal `G` that is an instance of `t`,
`P := fun y => G[s := y]`, as `induction` or `cases` would choose it. The
prover would have to find `P` by higher-order unification, which is not
pattern unification here (`P |a| ≟ |a| * |a| = a * a`). The other binders
determined by the match are instantiated, the rest stay quantified; the
original premise is kept. At most `limit` instances per premise. -/
def motiveInstances (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 4)
    (laws : Array Source := #[]) : MetaM (Array Source) := do
  let some goalSource := sources.find? (·.role == .negatedConjecture) | return #[]
  let some goal := goalSource.statement.consumeMData.not? | return #[]
  let candidates := openSubterms goal
  -- The local hypotheses (axioms proved by a local variable), which a motive
  -- over a local variable generalizes, as `induction x generalizing …` would.
  let hypotheses := sources.filterMap fun source => do
    guard (source.role == .axiom)
    let proof ← source.proof?
    guard proof.isFVar
    return source.statement
  -- The motives for `s`: `fun y => G[s := y]`, and for a local variable `s`
  -- that hypotheses mention, also `fun y => H₁[s := y] → … → G[s := y]`.
  let motives (s sType : Expr) : MetaM (Array Expr) := withLocalDeclD `y sType fun y => do
    let plain ← mkLambdaFVars #[y] ((← kabstract goal s).instantiate1 y)
    unless s.isFVar do return #[plain]
    let mentioning := hypotheses.filter (·.containsFVar s.fvarId!)
    if mentioning.isEmpty then return #[plain]
    let mut body := (← kabstract goal s).instantiate1 y
    for h in mentioning.reverse do
      body := mkForall `h .default ((← kabstract h s).instantiate1 y) body
    return #[← mkLambdaFVars #[y] body, plain]
  let mut result := #[]
  for source in sources ++ laws do
    -- Datatype induction laws (`laws`) are instantiated too.
    if source.role != .axiom && !laws.any (·.name == source.name) then continue
    let some proof := source.proof? | continue
    let saved ← saveState
    let found ← try
        withNewMCtxDepth do
          -- The premise's own universe parameters are open, as in `binderMatches`.
          let levelParams := (collectLevelParams {} source.statement).params.toList.filter
            (!fixedLevels.contains ·)
          let levels ← levelParams.mapM fun _ => mkFreshLevelMVar
          let statement := source.statement.instantiateLevelParams levelParams levels
          let proof := proof.instantiateLevelParams levelParams levels
          let (ms, _, body) ← forallMetaTelescopeReducing statement
          -- The conclusion behind the premises' implications.
          let (_, _, concl) ← forallMetaTelescopeReducing body
          let .mvar p := concl.getAppFn | return #[]
          unless concl.getAppNumArgs == 1 do return #[]
          let some i := ms.findIdx? (· == .mvar p) | return #[]
          let pattern := concl.appArg!
          let mut instances : Array (Expr × Expr) := #[]
          -- A datatype's induction law only at a local variable, as
          -- `induction x` would use it.
          let isLaw := laws.any (·.name == source.name)
          for s in candidates do
            if instances.size ≥ limit then break
            if isLaw && !s.isFVar then continue
            let sType ← inferType s
            for motive in ← motives s sType do
              if instances.size ≥ limit then break
              let saved ← saveState
              unless ← isDefEq (← inferType pattern) sType do saved.restore; continue
              unless ← withTransparency .instances (isDefEq pattern s) do saved.restore; continue
              unless ← isDefEq ms[i]! motive do saved.restore; continue
              let values ← ms.mapM instantiateMVars
              let open_ := values.filter (·.isMVar)
              let statement ← instantiateMVars (← inferType (mkAppN proof values))
              let statement ← mkForallFVars open_ (← Core.betaReduce statement)
              let instanceProof ← instantiateMVars (← mkLambdaFVars open_ (mkAppN proof values))
              -- Universe levels the match left open stay parameters.
              let statement ← instantiateMVars statement
              if statement.hasExprMVar || instanceProof.hasExprMVar || statement.hasLevelMVar ||
                  instanceProof.hasLevelMVar then saved.restore; continue
              unless ← isTypeCorrect instanceProof do saved.restore; continue
              instances := instances.push (statement, instanceProof)
              saved.restore
          return instances
      catch _ => pure #[]
    saved.restore
    for (statement, instanceProof) in found do
      result := result.push { name := source.name.appendIndexAfter (100 + result.size)
                              statement, proof? := some instanceProof }
  trace[vampire] "IR motive instances: {result.map (·.name)}"
  return result

end Instances

end VampireHammer.IR
