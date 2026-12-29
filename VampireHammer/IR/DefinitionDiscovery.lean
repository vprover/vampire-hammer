import VampireHammer.IR.InstanceBinders
import VampireHammer.Export.SearchBudget

/-! Checked definition equations for ground and polymorphic premises. -/

namespace VampireHammer.IR

open Lean Meta

namespace Instances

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

-- What the prover cannot use: a panic, or a structure of functions or proofs.
private def unusableRhs (rhs : Expr) : MetaM Bool := do
  if (rhs.find? fun e => e.isConstOf ``panicWithPosWithDecl || e.isConstOf ``panicWithPos ||
      e.isConstOf ``panic || e.isConstOf ``panicCore).isSome then return true
  if ← isConstructorApp rhs then
    if rhs.getAppArgs.any (·.isLambda) then return true
    for a in rhs.getAppArgs do
      if ← isProof a then return true
  return false

-- The occurrence `e` with its explicit non-type arguments open.
private def equationPattern (e : Expr) (n : Nat) : MetaM Expr := do
  let args := e.getAppArgs.extract 0 n
  let info ← getFunInfoNArgs e.getAppFn n
  let mut result := e.getAppFn
  for h : i in [:args.size] do
    let a := args[i]
    let explicit := info.paramInfo[i]?.any (·.binderInfo.isExplicit)
    result := mkApp result (← if explicit && !(← isType a) then mkFreshExprMVar (← inferType a) else pure a)
  return result

/-- A discovery pass shares a single limit and numbering across equations,
instance implementations and constructor forms. -/
private structure EquationBuffer where
  limit : Nat
  facts : IO.Ref (Array Source)
  seen : IO.Ref (Std.HashSet Expr)

private def EquationBuffer.full (out : EquationBuffer) : MetaM Bool := do
  return (← out.facts.get).size >= out.limit

private def EquationBuffer.push (out : EquationBuffer) (kind : String) (statement proof : Expr) :
    MetaM Unit := do
  if (← out.seen.get).contains statement then return
  out.seen.modify (·.insert statement)
  let index := (← out.facts.get).size
  let proof ← mkExpectedTypeHint proof statement
  out.facts.modify (·.push { name := Name.mkSimple s!"{kind}_{index}", statement, proof? := some proof })

private def addConstructorForms (facts : Array Source) (out : EquationBuffer) : MetaM Unit := do
  let values ← IO.mkRef (#[] : Array Expr)
  let mentionsSucc ← IO.mkRef false
  for statement in facts.map (·.statement) ++ (← out.facts.get).map (·.statement) do
    if statement.find? (·.isConstOf ``Nat.succ) |>.isSome then mentionsSucc.set true
    Meta.forEachExpr statement fun e => do
      if e.hasFVar || e.hasMVar || e.hasLooseBVars || (← values.get).size ≥ 32 then return
      unless e.isApp || e.isConst || e.isRawNatLit do return
      if (← values.get).contains e then return
      values.modify (·.push e)
  for e in ← values.get do
    if ← out.full then break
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
      out.push "constructor_form" statement (← mkEqRefl e)
    catch _ => saved.restore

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
values are left for the full pass. With `definitionsOnly`, skip those
ground-specific steps without restricting which definitions may be visited. -/
def equationClosure (facts : Array Source) (limit : Nat := 128) (rounds : Nat := 3)
    (propositions : Bool := false) (realize : Bool := true)
    (onlyDefinitions? : Option (Array Name) := none) (definitionsOnly := false) :
    MetaM (Array Source) := do
  let original ← getLCtx
  let includeGround := !definitionsOnly && onlyDefinitions?.isNone
  let out : EquationBuffer := ⟨limit, ← IO.mkRef #[], ← IO.mkRef {}⟩
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let eqnsCache ← IO.mkRef ({} : Std.HashMap Name (Option (Array EquationSource)))
  let local_ (e : Expr) : Bool := !e.hasAnyFVar (!original.contains ·)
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
    out.push kind statement proof
  let equations (e : Expr) : MetaM Unit := do
    let .const name _ := e.getAppFn | return
    let some eqns ← eqnsOf name | return
    for eqn in eqns.extract 0 8 do
      if ← out.full then return
      let saved ← saveState
      try
        let (c, eqnType) ← eqn.instantiate
        let (ms, _, type) ← forallMetaTelescopeReducing eqnType
        let some (_, lhs, rhs) := type.eq? | saved.restore; continue
        let n := lhs.getAppNumArgs
        if n > e.getAppNumArgs || lhs.getAppFn.constName? != some name then saved.restore; continue
        let p ← equationPattern e n
        unless ← withTransparency .instances (isDefEq lhs p) do saved.restore; continue
        if ← unusableRhs (← instantiateMVars rhs) then saved.restore; continue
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
      let p ← equationPattern e e.getAppNumArgs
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
      if ← out.full then return .done e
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
      if includeGround then implementation e
      equations e
      return .continue)
  let mut frontier := facts.map (·.statement)
  for _ in [:rounds] do
    let before := (← out.facts.get).size
    for statement in frontier do
      if !local_ statement then continue
      try scan statement catch _ => pure ()
    let now ← out.facts.get
    if now.size == before then break
    frontier := (now.extract before now.size).map (·.statement)
  if includeGround then addConstructorForms facts out
  out.facts.get

/-- Close a discovered equation and its proof in the same binder order.
Independent type parameters follow their first occurrence so that permuting
the premise binders does not create duplicates. Dependent class parameters
keep their original order. -/
private def closePolymorphicEquation (types instances : Array Expr) (eqn : Source) :
    MetaM (Option Source) := do
  let some proof := eqn.proof? | return none
  let used := (collectFVars {} eqn.statement).fvarIds.map mkFVar
  let types := used.filter types.contains
  if types.isEmpty then return none
  let binders := types ++ instances
  let statement ← mkForallFVars binders eqn.statement (usedOnly := true)
  let proof ← mkLambdaFVars binders proof (usedOnly := true)
  unless ← isDefEq (← inferType proof) statement do return none
  return some { eqn with statement, proof? := some proof }

private def premiseEquations (fact : Fact) (limit : Nat) : MetaM (Array Source) := do
  let kinds ← leadingBinders fact.statement
  forallBoundedTelescope fact.statement kinds.size fun params body => do
    let input : Source := { name := fact.name, statement := body }
    let equations ← equationClosure #[input] (limit := limit)
      (propositions := true) (realize := false) (definitionsOnly := true)
    let types := params.extract 0 fact.tyParams.size
    let instances := params.extract fact.tyParams.size params.size
    equations.filterMapM (closePolymorphicEquation types instances)

/-- Discover equations under the type and class binders of polymorphic premises.
Keep the binders local during discovery so that equation matching can see their
arguments. Abstract them again before leaving the telescope. -/
def polymorphicEquations (facts : Array Fact) (fixedLevels : List Name := [])
    (limit : Nat := 16) : MetaM (Array Source) := do
  -- Each premise can use different names for its universe parameters.
  -- Keep the declaration's own levels rigid in the duplicate check.
  let levelPrefix ← mkFreshId
  let key (e : Expr) :=
    let ps := (collectLevelParams {} e).params.toList.filter (!fixedLevels.contains ·)
    e.instantiateLevelParams ps (ps.mapIdx fun i _ => Level.param (.num levelPrefix i))
  let mut seen : Std.HashSet Expr := {}
  let budget ← Export.SearchBudget.create 2000
  let mut result := #[]
  for fact in facts do
    if result.size >= limit || (← budget.exhausted) then break
    unless fact.role == .axiom && !fact.tyParams.isEmpty do continue
    let some equations ← budget.run (premiseEquations fact limit) | continue
    for eqn in equations do
      if result.size >= limit then break
      let k := key eqn.statement
      unless seen.contains k do
        seen := seen.insert k
        result := result.push { eqn with name := Name.mkSimple s!"polymorphic_equation_{result.size}" }
  return result

end Instances

end VampireHammer.IR
