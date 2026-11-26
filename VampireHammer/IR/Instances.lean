import Lean
import VampireHammer.IR.Basic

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
    if info.paramInfo[i]?.any (·.binderInfo.isExplicit) && !args[i]!.consumeMData.isLit then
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

/-- Instantiations of a polymorphic source that make its instance prefixes
meet the ground prefixes `ground`, found by matching one pattern after the
other (each either matched to a ground prefix or skipped). -/
private partial def instantiations (source : Source) (levelParams : List Name) (kinds : Array Bool)
    (ground : Array Expr) (limit : Nat) : MetaM (Array Instantiation) := do
  let levelMVars ← levelParams.mapM fun _ => mkFreshLevelMVar
  let statement := source.statement.instantiateLevelParams levelParams levelMVars
  let (vars, _, body) ← forallMetaBoundedTelescope statement kinds.size
  let typeVars := (vars.zip kinds).filterMap fun (v, typeParam) => if typeParam then some v else none
  -- The body's only metavariables are the pattern variables.
  let patterns := (← prefixes body).filter (·.hasMVar)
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
    for g in ground do
      unless g.getAppFn.isConstOf head do continue
      attempts.modify (· - 1)
      let saved ← saveState
      if ← withTransparency .instances (isDefEq pattern g) then
        search (i + 1)
      saved.restore
    search (i + 1)
  search 0
  found.get

/-- Replace each polymorphic source whose instance prefixes meet ground ones
by its ground instances (at most `limit` each). Sources without type
parameters, without instance prefixes or without any match are kept. Level
parameters other than `fixedLevels` (the declaration's) are instantiated too. -/
def monomorphize (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8) :
    MetaM (Array Source) := do
  let mut ground := #[]
  for source in sources do
    for p in ← prefixes source.statement do
      if !p.hasMVar && !ground.contains p then ground := ground.push p
  let mut result := #[]
  for source in sources do
    let kinds ← leadingBinders source.statement
    unless kinds.any id do
      result := result.push source
      continue
    let levelParams := (collectLevelParams {} source.statement).params.toList.filter
      (!fixedLevels.contains ·)
    let saved ← saveState
    let insts ← try instantiations source levelParams kinds ground limit catch _ => pure #[]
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

/-- *Instance equations* instead of instantiated facts: a polymorphic fact
stays polymorphic, with its instances as variables of class sorts, and the
prover gets the definitional equalities it needs to use it.

Each polymorphic source is matched against the ground instance prefixes as in
`monomorphize`. For a match, the source is instantiated in Lean only to read
off its ground instance prefixes. Each of them that is definitionally equal (at
instance transparency) to a ground prefix of the problem with the same head
but differs syntactically gives, for every instance argument that differs,
the equation `argument of the lemma = argument of the problem`, proved by
`rfl`. For `add_comm` and a goal on `ℕ`:
`instHAdd(toAdd(I)) = instHAdd(instAddNat)`, with `I` the synthesized
`AddCommMagma ℕ` instance. Superposition into the lemma unifies its instance
variable with `I` and rewrites its operation to the goal's. Returns only the
equations (at most `limit` matches per source). -/
def instanceEquations (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8) :
    MetaM (Array Source) := do
  let ground ← groundPrefixes sources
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
          unless ← withNewMCtxDepth <| withTransparency .instances (isDefEq lemmaPrefix g) do continue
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
            let statement ← mkEq l r
            let proof ← mkExpectedTypeHint (← mkEqRefl l) statement
            unless ← isDefEq (← inferType proof) statement do continue
            seen := seen.push (l, r)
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

/-- *Instance unfolding equations*: a class operation applied to a concrete
instance (not a local instance variable) unfolds definitionally, one step at
instance transparency, to another class operation when the instance is built
structurally: `(f ⊔ g) x` at `Pi.instMax` is `f x ⊔ g x`, and `pure b` at
`List.instPure` is `[b]` (a constructor application). The prover cannot
see that; export `∀ x̄, op inst x̄ = unfolded`, with the explicit arguments
generalized, proved by `rfl`. Unfoldings into an implementation (`a + b` at
`instAddNat` to `Nat.add a b`) are not exported. At most `limit` equations. -/
def instanceUnfoldings (sources : Array Source) (limit : Nat := 32) : MetaM (Array Source) := do
  let found ← IO.mkRef (#[] : Array Source)
  let seen ← IO.mkRef (#[] : Array (Expr × Nat))
  let original ← getLCtx
  for source in sources do
    let _ ← Meta.transform source.statement (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      let some _ ← classOperation? e | return .continue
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
        let equationOf (lhs : Expr) (xs : Array Expr) : MetaM (Option (Expr × Expr)) := do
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
          -- structural follows; one out of a heterogeneous wrapper is not.
          let mut current := lhs
          let mut best : Option Expr := none
          for _ in [:4] do
            let some next ← unfoldOnce current | break
            if ← isRenaming next then
              unless heterogeneousOperations.contains current.getAppFn.constName! do best := some next
              current := next
            else
              best := some next
              break
          let some rhs := best | return none
          -- Structural results only: a class operation, a constructor
          -- application (`pure b` to `[b]`), or a definition that is not an
          -- implementation by recursion or matching (`Nat.add`).
          let structural ← match rhs.getAppFn with
            | .const n _ =>
              match env.find? n with
              | some (.ctorInfo _) => pure true
              | some (.defnInfo info) =>
                if (← classOperation? rhs).isSome then pure true
                else pure (info.value.find? fun e => match e with
                  | .const used _ => isAuxRecursor env used || isRecCore env used ||
                      isMatcherCore env used || used == ``WellFounded.fix || used == n
                  | _ => false).isNone
              | _ => pure false
            | _ => pure false
          unless structural do return none
          let statement ← mkForallFVars xs (← mkEq lhs rhs)
          let proof ← mkLambdaFVars xs (← mkEqRefl lhs)
          unless ← isDefEq (← inferType proof) statement do return none
          return some (statement, proof)
        -- Open a binder for each explicit argument; implicit arguments (`{α}`
        -- of `Pure.pure`, after the instance) keep their values.
        let rec build (j : Nat) (head : Expr) (vars : Array Expr) :
            MetaM (Option (Expr × Expr)) := do
          if h : j < rest.size then
            if explicitAt j then
              let .forallE n d _ _ ← whnf (← inferType head) | return none
              withLocalDeclD n d fun x => build (j + 1) (mkApp head x) (vars.push x)
            else build (j + 1) (mkApp head rest[j]) vars
          else equationOf head vars
        let equation? ← build 0 (mkAppN fn fixed) #[]
        if let some (statement, proof) := equation? then
          let index := (← found.get).size
          found.modify (·.push { name := Name.mkSimple s!"instance_unfolding_{index}", statement,
                                 proof? := some (← mkExpectedTypeHint proof statement) })
      catch _ => saved.restore
      return .continue)
  found.get

/-- *Membership unfolding equations* for opaque sets: for each `x ∈ op ā` in
the facts, with `op` a set operation (not a set variable), `x ∈ op ā` unfolds
definitionally (`whnf` at default transparency stops at the first logical
connective) to a formula about the arguments: `x ∈ s ∪ t` to
`x ∈ s ∨ x ∈ t`, `x ∈ sᶜ` to `x ∈ s → False`, `x ∈ Set.univ` to `True`. With
sets opaque the prover cannot see that; export
`∀ ā x, (x ∈ op ā) ↔ unfolded`, with the explicit arguments and the element
generalized, proved by `Iff.rfl`. At most `limit` equations. -/
def membershipUnfoldings (sources : Array Source) (limit : Nat := 32) : MetaM (Array Source) := do
  let found ← IO.mkRef (#[] : Array Source)
  let seen ← IO.mkRef (#[] : Array (Expr × Nat))
  let original ← getLCtx
  for source in sources do
    let _ ← Meta.transform source.statement (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      unless e.isAppOfArity ``Membership.mem 5 do return .continue
      let args := e.getAppArgs
      unless args[1]!.isAppOf `Set do return .continue
      let set := args[3]!
      let .const _ _ := set.getAppFn | return .continue
      -- The operation with its type and instance arguments; the explicit
      -- arguments are generalized.
      let op := set.getAppFn
      let opArgs := set.getAppArgs
      let info ← getFunInfoNArgs op opArgs.size
      let explicit := (List.range opArgs.size).filter fun i =>
        info.paramInfo[i]?.any (·.binderInfo.isExplicit)
      let fixedArgs := opArgs.mapIdx fun i a => if explicit.contains i then none else some a
      let pattern := mkAppN op (fixedArgs.filterMap id)
      unless (collectFVars {} pattern).fvarIds.all original.contains do return .continue
      let key := (pattern, opArgs.size)
      if (← seen.get).contains key then return .continue
      seen.modify (·.push key)
      let saved ← saveState
      try
        let domains ← explicit.toArray.mapM fun i => inferType opArgs[i]!
        if domains.any (·.hasAnyFVar (!original.contains ·)) then
          saved.restore; return .continue
        let equation? ← withLocalDecls (domains.mapIdx fun i d => (Name.mkSimple s!"a{i}", .default,
            fun _ => pure d)) fun ys => do
          let mut opArgs' := opArgs
          for (i, y) in explicit.zip ys.toList do opArgs' := opArgs'.set! i y
          let set' := mkAppN op opArgs'
          withLocalDeclD `x (← inferType args[4]!) fun x => do
            let lhs := mkAppN e.getAppFn (args.set! 3 set' |>.set! 4 x)
            let rhs ← whnfD lhs
            if rhs == lhs || rhs.isAppOf ``Membership.mem && rhs.getAppArgs[3]? == some set' then
              return none
            let statement ← mkForallFVars (ys ++ #[x]) (mkApp2 (mkConst ``Iff) lhs rhs)
            let proof ← mkLambdaFVars (ys ++ #[x]) (mkApp (mkConst ``Iff.refl) lhs)
            unless ← isDefEq (← inferType proof) statement do return none
            return some (statement, proof)
        if let some (statement, proof) := equation? then
          let index := (← found.get).size
          found.modify (·.push { name := Name.mkSimple s!"membership_unfolding_{index}", statement,
                                 proof? := some (← mkExpectedTypeHint proof statement) })
      catch _ => saved.restore
      return .continue)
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
    let mut others : Array FVarId := #[]
    let mut result := #[]
    for h : i in [:xs.size] do
      let x := xs[i]
      let type ← inferType x
      if type.isSort && !type.isProp then continue
      if ← isTypeLike type then
        result := result.push i
      else if !(← isProp type) && type.hasAnyFVar others.contains then
        -- A sort depending on a term (`P : RingPreordering F (toCommRing inst)`).
        result := result.push i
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
    if instances.isEmpty then return result.qsort (· < ·)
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
    (n : Nat) (values : Array (Option Expr)) (classical : Array Nat) : MetaM (Option Source) := do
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
    let given := (values[i]?).bind id
    if let some v := given then
      unless ← isDefEq (← inferType v) domain do return none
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

/-- The applications in `e` with a constant head and no loose bound
variables. -/
private partial def closedApplications (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut stack := [e]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    match e with
    | .app .. =>
      if e.getAppFn.isConst && !e.hasMVar then
        -- An application with bound variables contributes its longest closed
        -- prefix (`@Nat.find p inst` of `@Nat.find p inst h` under `∀ h`).
        let args := e.getAppArgs
        let closed := (args.toList.takeWhile (!·.hasLooseBVars)).length
        let candidate := if closed == args.size then e else mkAppN e.getAppFn (args.extract 0 closed)
        if closed > 0 && !candidate.hasLooseBVars && !found.contains candidate then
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
  let mut stack := [body]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    match e with
    | .app .. =>
      let args := e.getAppArgs
      if e.getAppFn.isConst then
        if let some j := (List.range args.size).reverse.find? (mentions args[·]!) then
          let p := mkAppN e.getAppFn (args.extract 0 (j + 1))
          if !p.hasLooseBVars && !found.contains p then found := found.push p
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
    (ground : Array Expr) (limit : Nat) : MetaM (Array (List Level × Array (Option Expr))) := do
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
  let rec search (i : Nat) (matched : Bool) : MetaM Unit := do
    if (← found.get).size ≥ limit || (← attempts.get) == 0 || (← steps.get) == 0 then return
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
      unless (← found.get).any (· == (levels, values)) do found.modify (·.push (levels, values))
      return
    let pattern := patterns[i]!
    let pattern ← instantiateMVars pattern
    let fn := pattern.getAppFn
    let k := pattern.getAppNumArgs
    for g in ground do
      unless g.getAppFn.constName? == fn.constName? do continue
      -- A ground application may be the closed prefix of one applied to bound
      -- variables (`update f a b` of `update f a b x`): it is compared with
      -- the pattern up to its length, the rest of the pattern left open.
      let m := min k g.getAppNumArgs
      if m == 0 then continue
      attempts.modify (· - 1)
      let saved ← saveState
      let ok ← withTransparency .instances
        (isDefEq (mkAppN fn (pattern.getAppArgs.extract 0 m)) (mkAppN fn (g.getAppArgs.extract 0 m)))
      if ok then
        search (i + 1) true
      saved.restore
    search (i + 1) matched
  search 0 false
  found.get

/-- The representable instances of one premise (`groundUnrepresentable`), or
`none` if it needs none or has none. -/
private def groundOne (source : Source) (fixedLevels : List Name) (limit : Nat)
    (ground : Array Expr) : MetaM (Option (Array Source)) := do
  let unrepresentable ← try unrepresentableBinders source.statement catch _ => pure #[]
  if unrepresentable.isEmpty || source.role != .axiom then return none
  -- Up to the last binder over a class or a type: instance terms in the
  -- statement may mention every instance binder.
  let n ← forallTelescope source.statement fun xs _ => do
    let mut n := unrepresentable.back! + 1
    for h : i in [:xs.size] do
      let type ← inferType xs[i]
      if (← isTypeLike type) || (← isClass? type).isSome then n := max n (i + 1)
    return n
  let levelParams := (collectLevelParams {} source.statement).params.toList.filter
    (!fixedLevels.contains ·)
  let saved ← saveState
  let insts ← try binderMatches source levelParams n ground limit catch _ => pure #[]
  saved.restore
  let candidates := insts.push (levelParams.map Level.param, #[])
  let mut found : Array Source := #[]
  for (levels, values) in candidates do
    let saved ← saveState
    let instance? ← try instantiateBinders source levelParams levels n values unrepresentable
      catch _ => pure none
    let some instance_ := instance? | saved.restore; continue
    if (← unrepresentableBinders instance_.statement).isEmpty &&
        !found.any (·.statement == instance_.statement) then
      found := found.push instance_
    else saved.restore
  trace[vampire] "IR unrepresentable binders {unrepresentable} of {source.name}: {found.size} instance(s)"
  if found.isEmpty then return none
  return some (found.mapIdx fun i s => { s with name := source.name.appendIndexAfter i })

/-- Replace each premise with leading binders the IR cannot quantify over
(`unrepresentableBinders`) by instances in which it can: its binders up to the
last such one are matched against the problem's applications of the same
constants (`binderMatches`), including those of the instances found for the
premises before it; binders left open by a match stay quantified. A premise
with unrepresentable `Decidable` binders also gets the variant with classical
instances, which is equivalent (`Decidable` is a subsingleton) and keeps it
general for `ite` and `dite`. A premise without any representable instance is
kept as it is (at most `limit` matches per premise). -/
def groundUnrepresentable (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 8) :
    MetaM (Array Source) := do
  let add (ground : Array Expr) (statement : Expr) : Array Expr :=
    (closedApplications statement).foldl
      (fun acc e => if acc.contains e then acc else acc.push e) ground
  let mut ground := sources.foldl (fun acc s => add acc s.statement) #[]
  -- Instances found for one premise supply applications to match the next
  -- (`Nat.find p inst` of an instance of `Nat.sInf_def` for `Nat.find_min'`);
  -- a second pass retries the premises left without instances.
  let mut results : Array (Option (Array Source)) := #[]
  for source in sources do
    let found ← groundOne source fixedLevels limit ground
    if let some instances := found then
      for i in instances do ground := add ground i.statement
    results := results.push found
  let mut result := #[]
  for (source, found) in sources.zip results do
    match found with
    | some instances => result := result ++ instances
    | none =>
      match ← groundOne source fixedLevels limit ground with
      | some instances => result := result ++ instances
      | none => result := result.push source
  return result

/-- Move the type binders of a premise's leading `∀` prefix to its front:
`∀ {c : Prop} {α : Sort u} (t : α), …` becomes `∀ {α} {c} (t : α), …`, so
that `α` is a type parameter of the fact rather than a quantifier over types
inside it (which the rank-1 IR cannot express). A type binder's own type
(`Sort u`) mentions no other binder, so the reordering is always possible; the
proof is applied in the original order. -/
def hoistTypeBinders (source : Source) : MetaM Source := do
  let some proof := source.proof? | return source
  forallTelescope source.statement fun xs body => do
    let isType (x : Expr) : MetaM Bool := do
      return match ← inferType x with
        | .sort l => l.normalize != .zero
        | _ => false
    let types ← xs.filterM isType
    let others ← xs.filterM fun x => return !(← isType x)
    let order := types ++ others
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
def motiveInstances (sources : Array Source) (fixedLevels : List Name) (limit : Nat := 4) :
    MetaM (Array Source) := do
  let some goalSource := sources.find? (·.role == .negatedConjecture) | return #[]
  let some goal := goalSource.statement.consumeMData.not? | return #[]
  let candidates := openSubterms goal
  let mut result := #[]
  for source in sources do
    if source.role != .axiom then continue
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
          for s in candidates do
            if instances.size ≥ limit then break
            let saved ← saveState
            let sType ← inferType s
            unless ← isDefEq (← inferType pattern) sType do saved.restore; continue
            unless ← withTransparency .instances (isDefEq pattern s) do saved.restore; continue
            let motive ← withLocalDeclD `y sType fun y => do
              mkLambdaFVars #[y] ((← kabstract goal s).instantiate1 y)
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
