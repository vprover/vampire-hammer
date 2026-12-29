import VampireHammer.IR.InstanceBinders
import VampireHammer.Options

/-! Checked unfoldings for class operations and set membership. -/

namespace VampireHammer.IR

open Lean Meta

namespace Instances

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

end Instances

end VampireHammer.IR
