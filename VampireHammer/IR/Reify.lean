import VampireHammer.IR.Basic
import VampireHammer.IR.Check
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Reification: Lean `Expr` → IR

Reification walks a Lean proposition and keeps as much structure as the IR can
express:

* logical connectives, quantifiers over types, `=`, `≠`, `∃` and (optionally)
  `ite` become built-ins;
* a global constant whose type is `(α₁ … αₖ : Sort _) → τ₁ → … → τₙ → σ`, with
  non-dependent, non-proof parameters `τᵢ`, becomes a polymorphic constant with
  `k` type parameters (so instance arguments become ordinary term arguments);
* a global type former `(α₁ … αₖ : Sort _) → Sort _` becomes a type constructor;
* leading `∀ α : Sort u` binders of a fact become its type parameters.

Everything else is *atomized*: the subterm is abstracted over the bound
variables and type variables it mentions, and the resulting closed Lean term
becomes a constant (or type constructor), applied back to those variables.
Atomization is the fallback whenever the structural translation fails, so it
only fails when the subterm's own type cannot be expressed (for example a
dependent type or a proof).

Atoms are identified by their abstracted Lean term, up to `Expr` equality
after erasing metadata. Definitionally equal but syntactically different
atoms (for example two instance paths) currently stay distinct symbols.
-/

namespace VampireHammer.IR

open Lean Meta

/-- Identity of a declared symbol during reification. -/
inductive SymKey where
  /-- A global constant. `levels` is empty when its universe levels are
  re-inferred from the type arguments at each use. -/
  | global (name : Name) (levels : List Level)
  /-- An abstracted closed Lean expression. -/
  | expr (e : Expr)
  deriving BEq, Hashable, Inhabited

structure ReifyConfig where
  /-- Translate `ite` as the built-in conditional. Interpretation synthesizes
  the `Decidable` instance again, which need not be definitionally equal to the
  source instance; the frontend retries without the built-in in that case. -/
  iteBuiltin : Bool := true
  /-- Specialize a global constant to its closed instance arguments: the
  prefix `@f τ… inst…` up to the last instance argument becomes one symbol
  (polymorphic in the type variables it mentions), so that instance terms do
  not become IR terms and class types do not become sorts. -/
  specializeInstances : Bool := true
  /-- Keep `Set α` an opaque sort, with `x ∈ s` as membership, instead of the
  predicate type `α → Prop` it unfolds to. -/
  opaqueSets : Bool := true
  /-- Sorts do not depend on instance arguments (`vampire.irEraseInstanceSorts`). -/
  erasedInstances : Bool := false
  /-- Check individual application types before committing to their structural
  translation. Used only when a fully reified fact fails the IR type checker. -/
  checkApplications : Bool := false
  /-- Shared quantified subformulas to represent by interpreted predicates.
  The keys abstract over the surrounding binders. -/
  namedQuantifiers : Array Expr := #[]
  deriving Inhabited

structure ReifyContext where
  config : ReifyConfig := {}
  /-- An unfolded type former must have a structural schema. Abstracting an
  opaque subexpression over its free variables does not commute with substitution. -/
  structuralTypesOnly : Bool := false
  /-- Lean fvars standing for `Ty.var 0, Ty.var 1, …`. -/
  tyVars : Array FVarId := #[]
  /-- Lean fvars of the enclosing IR binders, outermost first. -/
  bound : Array FVarId := #[]
  /-- IR types of `bound`, in the same order. -/
  boundTys : Array Ty := #[]
  /-- Where to record the instances of the instance-erased sorts reified
  (`Annotations`), when reifying a declaration's type. -/
  annotations? : Option (IO.Ref Annotations) := none

structure ReifyState where
  sig : Signature := {}
  tyconIds : Std.HashMap SymKey Nat := {}
  constIds : Std.HashMap SymKey Nat := {}
  /-- Schemas of defined type formers, indexed by name, levels, and set encoding. -/
  typeSchemas : Std.HashMap (Name × List Level × Bool) (Option Ty) := {}
  /-- Global constants without a polymorphic IR signature. -/
  rejectedGlobals : Std.HashSet SymKey := {}
  /-- Existing declarations retained verbatim while enriching a checked problem. -/
  frozenTycons : Nat := 0
  frozenConsts : Nat := 0
  deriving Inhabited

abbrev ReifyM := ReaderT ReifyContext (StateRefT ReifyState MetaM)

namespace Reify

private def unsupported (message : MessageData) : ReifyM α :=
  throwError m!"IR reification: {message}"

/-- Remove all metadata, so that atom keys compare structurally. -/
partial def eraseMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ body => some (eraseMData body)
    | _ => none

/-- Recognize the same subformula under different numbers of outer binders.
This only chooses when to abstract. `atomTermCore` gives each resulting
symbol its checked interpretation, including all bound arguments. -/
def quantifierKey (e : Expr) (bound : FVarId → Bool) : Expr :=
  let vars := (collectFVars {} e).fvarIds.filter bound
  (eraseMData e).abstract (vars.map .fvar)

/-- Run `structural`; if it fails, discard its symbol table changes and run
`fallback` instead. Interrupts and runtime limits are never caught. -/
private def withFallback (structural fallback : ReifyM α) : ReifyM α := do
  let saved ← get
  try structural catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    -- Keep negative results: a rejected global stays rejected.
    let rejectedGlobals := (← get).rejectedGlobals
    set { saved with rejectedGlobals }
    fallback

/-- Strip metadata and the binder annotations `outParam`, `semiOutParam`,
`optParam` and `autoParam`, which do not change the meaning of a type. -/
partial def cleanType (e : Expr) : Expr :=
  -- `(fun x => A) i`, as instantiating a family at an index leaves it, is `A`.
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``outParam 1 || e.isAppOfArity ``semiOutParam 1 ||
      e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then
    cleanType e.getAppArgs[0]!
  else e

/-- `Sort l` for a level that is not `0`: a binder over types. `Prop` binders
quantify over propositions, which are ordinary terms of type `Ty.prop`. -/
def isTypeParamDomain (domain : Expr) : Bool :=
  match cleanType domain with
  | .sort l => l.normalize != .zero
  | _ => false

private def isPropSort (e : Expr) : Bool :=
  match e with
  | .sort l => l.normalize == .zero
  | _ => false

/-- The number of leading type parameters of a constant's type and whether all
universe parameters of the constant occur in their sorts, so that the levels
can be re-inferred from the type arguments. -/
private def typeParamPrefix (type : Expr) (levelParams : List Name) : Nat × Bool :=
  go type 0 {}
where
  go : Expr → Nat → CollectLevelParams.State → Nat × Bool
    | .forallE _ d b _, k, s =>
      if isTypeParamDomain d then go b (k + 1) (collectLevelParams s d)
      else (k, levelParams.all s.params.contains)
    | .mdata _ e, k, s => go e k s
    | _, k, s => (k, levelParams.all s.params.contains)

/-- A named quotient relation determined entirely by its type parameters.
Local relations and relations with term indices retain the opaque encoding. -/
private def quotientRelation? (relation : Expr) : MetaM (Option (ConstantInfo × Array Expr)) := do
  let relation := relation.consumeMData
  let .const name _ := relation.getAppFn | return none
  let args := relation.getAppArgs
  if args.isEmpty then return none
  let info ← getConstInfo name
  let (arity, determined) := typeParamPrefix info.type info.levelParams
  unless determined && args.size == arity do return none
  return some (info, args)

/-- The universe parameters occurring in the sorts of the leading type binders
of `type`: the type arguments determine them. -/
private def typeParamLevels (type : Expr) : Array Name :=
  go type {}
where
  go : Expr → CollectLevelParams.State → Array Name
    | .forallE _ d b _, s => if isTypeParamDomain d then go b (collectLevelParams s d) else s.params
    | .mdata _ e, s => go e s
    | _, s => s.params

/-- Whether `type` is `(α₁ … αₙ : Sort _) → Sort _` for exactly `n` binders. -/
private def isTypeFormer : Expr → Nat → Bool
  | .forallE _ d b _, n + 1 => isTypeParamDomain d && isTypeFormer b n
  | .mdata _ e, n => isTypeFormer e n
  | .sort _, 0 => true
  | _, _ => false

private def globalInterp (info : ConstantInfo) (levelsDetermined : Bool) (levels : List Level) :
    Interp :=
  if levelsDetermined then
    { levelParams := info.levelParams, value := .const info.name (info.levelParams.map .param) }
  else
    { value := .const info.name levels }

private def atomInterp (key : Expr) : Interp :=
  { levelParams := (collectLevelParams {} key).params.toList, value := key }

/-- `fun vars => e` as an atom key, with the universe levels of the abstracted
binders' sorts renamed canonically (`_ir_u0`, …) and returned as the key's
parameters to re-infer at each use, so that `α : Type v` and `T0 : Type u`
give the same key. -/
private def canonicalKey (vars : Array FVarId) (e : Expr) : MetaM (Expr × List Name) := do
  let key := eraseMData (← mkLambdaFVars (vars.map .fvar) e)
  let mut binderParams : Array Name := #[]
  for x in vars do
    for p in (collectLevelParams {} (← instantiateMVars (← x.getType))).params do
      unless binderParams.contains p do binderParams := binderParams.push p
  let canonical := binderParams.mapIdx fun i _ => Name.mkSimple s!"_ir_u{i}"
  let key := key.instantiateLevelParams binderParams.toList (canonical.toList.map .param)
  let others := (collectLevelParams {} key).params.toList.filter (!canonical.contains ·)
  return (key, canonical.toList ++ others)

private def stableHintsKey : Name := `VampireHammer.IR.stableHints

/-- Keep local symbol names reproducible when recording and replaying certificates. -/
def withStableHints (opts : Options) : Options := opts.setBool stableHintsKey true

/-- A readable hint for the head symbol of an abstracted atom. -/
private partial def hint (e : Expr) : MetaM String := do
  match e with
  | .lam _ _ body _ => hint body
  | .mdata _ e => hint e
  | _ =>
    match e.getAppFn with
    | .const n _ => pure n.toString
    | .fvar x =>
      match (← getLCtx).find? x with
      -- The symbol ID disambiguates locals. Macro scopes change even
      -- between two runs of goal preparation in the same declaration.
      | some decl =>
        if (← getOptions).getBool stableHintsKey false then
          pure decl.userName.eraseMacroScopes.toString
        else pure decl.userName.toString
      | none => pure "local"
    | .lit (.natVal n) => pure s!"lit_{n}"
    | .proj s i _ => pure s!"{s}_{i}"
    | _ => pure "atom"

private def tyconId (key : SymKey) (mk : Unit → ReifyM TyConDecl) : ReifyM Nat := do
  if let some id := (← get).tyconIds[key]? then return id
  let decl ← mk ()
  modifyGet fun s =>
    let id := s.sig.tycons.size
    (id, { s with
      sig := { s.sig with tycons := s.sig.tycons.push decl }
      tyconIds := s.tyconIds.insert key id })

/-- Whether `general` is strictly more general than `specific` in its
canonical universe parameters: `specific` is an instance of it
(`fun (α : Sort u) => …` over `fun (α : Type u) => …`, or over a ground key),
but not conversely. -/
private def moreGeneral (general specific : Expr) : MetaM Bool := do
  let canonical (e : Expr) := (collectLevelParams {} e).params.toList.filter
    (fun p => "_ir_u".isPrefixOf p.toString)
  let instanceOf (e target : Expr) : MetaM Bool := withNewMCtxDepth do
    let params := canonical e
    let e := e.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
    withTransparency .instances (isDefEq e target)
  return (← instanceOf general specific) && !(← instanceOf specific general)

/-- The head of an opaque sort key, for comparing spellings: its constant, or
the structure field of a raw projection (`((toQuiver C inst).1) X Y`, the
spelling of `X ⟶ Y` that instance reduction leaves), or a local family
(`β i` and `β ↑⟨i, hi⟩`). -/
private def sortHead? : Expr → Option Name
  | .const name _ => some name
  | .fvar x => some x.name
  | .proj structureName index _ => some (structureName.str s!"proj_{index}")
  | _ => none

/-- `check` within `heartbeats` (in thousands); `false` when it runs out. -/
private def checkWithin (check : MetaM Bool) (heartbeats : Nat := 2000) : MetaM Bool := do
  let saved ← saveState
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := heartbeats * 1000 }) check)
    fun error => do
      if error.isInterrupt then throw error
      saved.restore
      pure false

/-- An existing opaque sort key definitionally equal to `key` (with the same
arity and head), or `key` itself: at instance transparency, else at default
transparency within a budget. Propositions are compared at default
transparency, whatever their heads. -/
private def sameSort (key : Expr) (arity : Nat) : ReifyM Expr := do
  -- The head constant, or `∀` for a family (`(a b : α) → Decidable (a = b)`).
  let head (e : Expr) : Option Name :=
    if e.isForall then some `forall else sortHead? e.getAppFn
  let body (e : Expr) : Expr := Id.run do
    let mut e := e
    while e.isLambda do e := e.bindingBody!
    return e
  -- A proposition (family) used as a sort is one sort with every
  -- definitionally equal spelling, compared at default transparency and
  -- whatever its head: a structure constructor's proof field is typed from
  -- its binder (`∀ x, e (x + a) = e x + a`), the proof passed to it may have
  -- its own declared type (`Function.Semiconj ⇑e (· + a) (· + a)`).
  let propFamily (e : Expr) : MetaM Bool := lambdaTelescope e fun _ b => isProp b
  let keyIsProp ← propFamily key
  for (k, id) in (← get).tyconIds.toList do
    let .expr existing := k | continue
    if existing == key then return key
    unless (← get).sig.tycons[id]!.arity == arity do continue
    let bothProps ← pure keyIsProp <&&> propFamily existing
    unless bothProps || (head (body existing) == head (body key) && (head (body key)).isSome) do
      continue
    -- The canonical universe parameters (`_ir_u…`) of either key may be
    -- instantiated: a lemma's `fun {α : Type _ir_u0} => …` and the goal's
    -- `fun {α : Type} => …` are one sort (type parameters are universe-free).
    let generic (e : Expr) : MetaM Expr := do
      let params := (collectLevelParams {} e).params.toList.filter
        (fun p => "_ir_u".isPrefixOf p.toString)
      return e.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
    let transparency := if bothProps then .default else .instances
    let compare (transparency : TransparencyMode) : MetaM Bool :=
      withNewMCtxDepth <| withTransparency transparency do
        isDefEq (← generic existing) (← generic key)
    let same ← compare transparency
    -- Two spellings of one type can also differ by a plain definition or a
    -- projection of a constructor: `X ⟶ (Functor.fromPUnit Y).obj ⟨⟨⟩⟩` is
    -- `X ⟶ Y`, and `Option NNReal` is `Option {r : ℝ // 0 ≤ r}`. Split, the
    -- facts on either side could never meet. Compare at default
    -- transparency within a small budget.
    let same ← if same || bothProps then pure same else checkWithin (compare .default)
    if same then
      -- Keep the more general key as the sort's meaning: it also interprets
      -- the ground uses, whose levels are re-inferred.
      if ← moreGeneral key existing then
        if id < (← get).frozenTycons then continue
        let levelParams := (collectLevelParams {} key).params.toList
        modify fun s => { s with
          sig := { s.sig with tycons := s.sig.tycons.modify id fun decl =>
            { decl with interp := { decl.interp with levelParams, value := key } } }
          tyconIds := s.tyconIds.insert (.expr key) id }
        return key
      return existing
  return key

/-- An existing atom sort family `fun α₁ … αₖ => T` (`k > 0`) and types
`τ₁ … τₖ` with `T[τ̄] ≡ key`, for a ground key; matched at instance
transparency, with the family's canonical universe parameters open. -/
private def familyInstance? (key : Expr) : ReifyM (Option (Nat × Array Expr)) := do
  let head (e : Expr) : Option Name :=
    if e.isForall then some `forall else sortHead? e.getAppFn
  let some keyHead := head key | return none
  for (k, id) in (← get).tyconIds.toList do
    let .expr family := k | continue
    let arity := (← get).sig.tycons[id]!.arity
    if arity == 0 || !family.isLambda then continue
    let params := (collectLevelParams {} family).params.toList.filter
      (fun p => "_ir_u".isPrefixOf p.toString)
    let found? ← withNewMCtxDepth do
      let family := family.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
      let (args, _, body) ← lambdaMetaTelescope family (some arity)
      unless head body == some keyHead do return none
      unless ← withTransparency .instances (isDefEq body key) do return none
      let args ← args.mapM instantiateMVars
      if args.any (·.hasMVar) then return none
      return some args
    if let some args := found? then return some (id, args)
  return none

/-- An existing atom key for a proof of the same proposition as the proof
`key` (both abstracted the same way), or `key` itself. -/
private def sameProof (key : Expr) : ReifyM Expr := do
  let type ← inferType key
  for (k, _) in (← get).constIds.toList do
    let .expr existing := k | continue
    if existing == key then return key
    unless ← isProof existing do continue
    -- Default transparency, as for proposition sorts (`sameSort`): a field's
    -- `∀ x, e (x + a) = e x + a` and `Function.Semiconj ⇑e (· + a) (· + a)`.
    if ← withNewMCtxDepth (isDefEq (← inferType existing) type) then
      return existing
  return key

/-- An existing atom key equal to `key` (same head and number of type
parameters) up to its canonical universe parameters, or `key` itself; the
more general key is kept as the atom's meaning (see `sameSort`). -/
private def sameAtom (key : Expr) (tyParams : Nat) : ReifyM Expr := do
  let body (e : Expr) : Expr := Id.run do
    let mut e := e
    while e.isLambda do e := e.bindingBody!
    return e
  let head (e : Expr) : Option Name := (body e).getAppFn.constName?
  let some keyHead := head key | return key
  let canonical (e : Expr) := (collectLevelParams {} e).params.toList.filter
    (fun p => "_ir_u".isPrefixOf p.toString)
  let generic (e : Expr) : MetaM Expr := do
    let params := canonical e
    return e.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
  for (k, id) in (← get).constIds.toList do
    let .expr existing := k | continue
    if existing == key then return key
    unless head existing == some keyHead do continue
    unless (← get).sig.consts[id]!.tyParams == tyParams do continue
    let same ← withNewMCtxDepth <| withTransparency .instances do
      isDefEq (← generic existing) (← generic key)
    unless same do continue
    if ← moreGeneral key existing then
      if id < (← get).frozenConsts then continue
      modify fun s => { s with
        sig := { s.sig with consts := s.sig.consts.modify id fun decl =>
          { decl with interp := some (atomInterp key) } }
        constIds := s.constIds.insert (.expr key) id }
      return key
    return existing
  return key

/-- An existing parametric atom `fun T̄ x̄ => t` (with parameters) and
arguments `τ̄ ā` with `t[τ̄, ā] ≡ key`, for a ground key: the lemma's numeral
`fun T inst => @OfNat.ofNat T 2 (… inst …)` at `ℤ` and `Int.instSemiring`.
Matched at instance transparency; every parameter must be determined. -/
private def atomFamilyInstance? (key : Expr) : ReifyM (Option (Nat × Array Expr × Array Expr)) := do
  let body (e : Expr) : Expr := Id.run do
    let mut e := e
    while e.isLambda do e := e.bindingBody!
    return e
  -- The head: a constant, or a local (a set `R` as a predicate: `R (a, b)`).
  let head (e : Expr) : Option Expr := match e.getAppFn with
    | .const name _ => some (.const name [])
    | f@(.fvar _) => some f
    | _ => none
  let some keyHead := head key | return none
  for (k, id) in (← get).constIds.toList do
    let .expr family := k | continue
    unless family.isLambda && head (body family) == some keyHead do continue
    let tyParams := (← get).sig.consts[id]!.tyParams
    let params := (collectLevelParams {} family).params.toList.filter
      (fun p => "_ir_u".isPrefixOf p.toString)
    let found? ← withNewMCtxDepth do
      let family := family.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
      let (args, _, inner) ← lambdaMetaTelescope family
      if args.size < tyParams then return none
      unless ← withTransparency .instances (isDefEq inner key) do return none
      let args ← args.mapM instantiateMVars
      if args.any (·.hasMVar) then return none
      return some args
    if let some args := found? then
      return some (id, args.extract 0 tyParams, args.extract tyParams args.size)
  return none

private def constId (key : SymKey) (mk : Unit → ReifyM ConstDecl) : ReifyM Nat := do
  if let some id := (← get).constIds[key]? then return id
  let decl ← mk ()
  modifyGet fun s =>
    let id := s.sig.consts.size
    (id, { s with
      sig := { s.sig with consts := s.sig.consts.push decl }
      constIds := s.constIds.insert key id })

private def tyVarIndex (x : FVarId) : ReifyM Nat := do
  let some i := (← read).tyVars.findIdx? (· == x)
    | unsupported m!"{Expr.fvar x} is not a type variable"
  return i

/-- The de Bruijn index of a bound term variable, if `x` is one. -/
private def boundIndex? (x : FVarId) : ReifyM (Option Nat) := do
  let ctx ← read
  return ctx.bound.findIdx? (· == x) |>.map (ctx.bound.size - 1 - ·)

/-- Run `k` under a new IR binder of Lean type `domain` and IR type `ty`. -/
private def withBound (name : Name) (bi : BinderInfo) (domain : Expr) (ty : Ty)
    (k : Expr → ReifyM α) : ReifyM α :=
  withLocalDecl name bi domain fun x =>
    withReader (fun c => { c with bound := c.bound.push x.fvarId!, boundTys := c.boundTys.push ty })
      (k x)

/-- Report an inconsistent application early enough for the caller's
structural or interpreted-atom fallback to run. The whole-fact checker still
validates the final problem. -/
private def validateApplication (term : Tm) : ReifyM Tm := do
  let ctx ← read
  if ctx.config.checkApplications then
    if let .error reason := (← get).sig.inferTm ctx.tyVars.size ctx.boundTys.reverse.toList term then
      unsupported m!"{reason}"
  return term

/-- A term in a type may be fixed by its carrier and local instances.
For example, the index `RingHom.id 𝕜` of a linear map mentions the
scalar type and its operations. It stays fixed as the map varies.
Variables bound by the formula and genuine data indices must still
go through the dependent application encoding. -/
private def fixedIndex (index : Expr) : ReifyM Bool := do
  let ctx ← read
  for x in (collectFVars {} index).fvarIds do
    if ctx.bound.contains x || ctx.tyVars.contains x then return false
    let type ← instantiateMVars (← x.getType)
    -- A local type family used as a parameter, as in `Sigma β`, is fixed
    -- too. Do not treat predicates or expressions containing data indices
    -- as type families.
    if index == .fvar x && type.isForall && isTypeParamDomain type.getForallBody then continue
    unless type.isSort || (← isClass? type).isSome do return false
  return true

mutual

/-- Translate a Lean type. -/
partial def reifyType (e : Expr) : ReifyM Ty := do
  let e := cleanType e
  if let .const name levels := e.getAppFn then
    if let some info@(.defnInfo _) := (← getEnv).find? name then
      let args := e.getAppArgs
      if isTypeFormer info.type args.size then
        if let some ty ← definedTypeFormer info levels args then return ty
  -- A type abbreviation and its unfolding are one sort: `α ≃o β` and
  -- `RelIso (· ≤ ·) (· ≤ ·)`, or a class abbreviation (`DecidableEq α`) and
  -- its instance family `(a b : α) → Decidable (a = b)`, as normalization may
  -- leave it. Unfold reducible heads.
  let e ← match e.getAppFn with
    | .const name _ =>
      if (← getReducibilityStatus name) == .reducible then
        pure (cleanType (← whnfR e))
      else pure e
    | _ => pure e
  -- A type synonym (`Colex α := α`, `WithTop α := Option α`) is the type it
  -- stands for: Lean identifies them definitionally, and an instance term
  -- (`Colex.instAdd : Add (Colex α)`) may meet the other spelling
  -- (`IsLeftCancelAdd α`) after normalization. (A set stays a set when sets
  -- are opaque.)
  if let .const name _ := e.getAppFn then
    if let some (.defnInfo _) := (← getEnv).find? name then
      unless (← read).config.opaqueSets && name == `Set do
        let unfolded := cleanType (← whnfD e)
        if unfolded != e && !unfolded.isForall then return ← reifyType unfolded
  if isPropSort e then return .prop
  let ctx ← read
  -- Instance-erased sorts: `@MulAction G α inst` is `MulAction(G, α)` for
  -- every instance, also a bound instance variable of the fact.
  if ctx.config.erasedInstances then
    if let some ty ← erasedInstanceSort? e then return ty
  if e.hasAnyFVar ctx.bound.contains then
    -- With erased instance sorts, a bound instance may occur in the type
    -- arguments (`SetLike (@Subgroup G inst) G`), which erase it in turn.
    let instancesOnly ← pure ctx.config.erasedInstances <&&> pure e.getAppFn.isConst <&&>
      (collectFVars {} e).fvarIds.allM fun x => do
        if !ctx.bound.contains x then return true
        return (← isClass? (← x.getType)).isSome
    unless instancesOnly do unsupported m!"type {e} depends on a bound term variable"
  match e with
  | .sort _ => unsupported m!"universe {e} used as a type"
  | .fvar x =>
    if ctx.tyVars.contains x then return .var (← tyVarIndex x)
    atomType e
  | .forallE _ d b _ =>
    -- A proposition used as a type is an atomic sort whose elements are its
    -- proofs; it is never assumed to be nonempty.
    if ← isProp e then return ← atomType e
    -- Unsupported, not an opaque sort: `prefixAtom` relies on this to choose
    -- a longer prefix (`@OfNat.ofNat α 0 inst` rather than `@OfNat.ofNat α`).
    if b.hasLooseBVars then
      -- A family of instances (`DecidableEq α`, unfolded by normalization to
      -- `(a b : α) → Decidable (a = b)`) is an opaque class sort.
      -- Only a family whose binders are not proofs about earlier ones, unlike
      -- a structure constructor's type (`SemilatticeInf.mk`, with proof
      -- fields about earlier fields), which is a function, not a sort. Its
      -- indices may depend on each other: `(a : α) → (b : β a) → Zero (γ a b)`.
      let independent ← forallTelescopeReducing e fun xs _ => do
        let mut earlier : Array FVarId := #[]
        for x in xs do
          let type ← inferType x
          if type.hasAnyFVar earlier.contains && (← isProp type) then return false
          earlier := earlier.push x.fvarId!
        return true
      if independent && (← isClass? e).isSome then return ← atomType e
      unsupported m!"dependent function type {e}"
    return .arrow (← reifyType d) (← reifyType b)
  | _ =>
    if ← isProp e then return ← atomType e
    -- A type defined as a function type (`Set α := α → Prop`) is that function
    -- type: its terms are applied to arguments (`s x`), so an opaque sort would
    -- make the problem ill-typed.
    unless ctx.config.opaqueSets && e.isAppOf `Set do
      if let .forallE _ d b _ ← whnfD e then
        unless b.hasLooseBVars do return .arrow (← reifyType d) (← reifyType b)
    if e.isAppOfArity ``Quot 2 then
      return ← withFallback (quotientType e.appArg!) (atomType e)
    match e.getAppFn with
    | .const n ls => withFallback (globalType n ls e.getAppArgs) (atomType e)
    | _ => atomType e

/-- A quotient by a global relation applied only to type parameters has a
structural schema. Build it at the relation's formal parameters so that
`Sym2 (α × β)` and `Quot (Sym2.Rel (α × β))` use the same unary constructor.
The relation determines the carrier, here `(α × β) × (α × β)`. -/
partial def quotientType (relation : Expr) : ReifyM Ty := do
  let some (info, args) ← quotientRelation? relation | unsupported m!"opaque quotient relation"
  let id ← forallBoundedTelescope info.type args.size fun params _ => do
    let head := mkConst info.name (info.levelParams.map .param)
    let body ← mkAppM ``Quot #[mkAppN head params]
    let (key, levelParams) ← canonicalKey (params.map (·.fvarId!)) body
    tyconId (.expr key) fun _ =>
      pure { name := s!"Quot_{info.name}", arity := args.size, interp := { levelParams, value := key } }
  return .con id (← args.toList.mapM reifyType)

/-- Translate a type definition at its formal parameters before instantiating
its IR schema. For example, `WithTop α` has schema `Option α`. A type family
whose body needs an opaque sort, such as a quotient by a local relation, keeps its
own constructor. Otherwise the same family would acquire different arities
at `F α` and `F (α × β)`. A definition without parameters (`ZFSet`,
`Stmt' := TM2.Stmt (fun _ => Γ') Λ' (Option Γ')`) has no arity to keep:
`none`, and the caller unfolds it like any type synonym, so it is one sort
with the type of its unfolding's constructors (`Quot.mk`, `TM2.Stmt.goto`). -/
partial def definedTypeFormer (info : ConstantInfo) (levels : List Level)
    (args : Array Expr) : ReifyM (Option Ty) := do
  let opaqueSets := (← read).config.opaqueSets
  let key := (info.name, levels, opaqueSets)
  let schema ← if let some schema := (← get).typeSchemas[key]? then pure schema else do
    let type ← instantiateTypeLevelParams info.toConstantVal levels
    let schema ← forallTelescope type fun params _ =>
      withReader (fun c => { c with tyVars := params.map (·.fvarId!), bound := #[], boundTys := #[]
                                    structuralTypesOnly := true }) do
        if opaqueSets && info.name == `Set then return none
        let head := mkConst info.name levels
        let some body ← withTransparency .default (unfoldDefinition? (mkAppN head params))
          | return none
        withFallback (some <$> reifyType body) (pure none)
    modify fun s => { s with typeSchemas := s.typeSchemas.insert key schema }
    pure schema
  let some schema := schema
    | if args.isEmpty && !(opaqueSets && info.name == `Set) then return none
      return some (← globalType info.name levels args)
  -- A definition can erase arguments. Reify only the types its schema uses.
  let rec instantiate : Ty → ReifyM Ty
    | .var i => reifyType args[i]!
    | .prop => pure .prop
    | .con id tys => return .con id (← tys.mapM instantiate)
    | .arrow dom cod => return .arrow (← instantiate dom) (← instantiate cod)
  return some (← instantiate schema)

/-- A global type former applied to types, such as `List α` or `Nat`. -/
partial def globalType (n : Name) (levels : List Level) (args : Array Expr) : ReifyM Ty := do
  let info ← getConstInfo n
  unless isTypeFormer info.type args.size do
    unsupported m!"{n} is not a type former of arity {args.size}"
  let (_, determined) := typeParamPrefix info.type info.levelParams
  if determined then
    let id ← tyconId (.global n []) fun _ =>
      pure { name := n.toString, arity := args.size, interp := globalInterp info true levels }
    return .con id (← args.toList.mapM reifyType)
  -- Levels that the type arguments determine (`u` of `Category.{v, u} C`
  -- with `C : Type u`) are re-inferred at each use: only the others tell
  -- sorts apart, so a lemma's `Category.{v, u'} C` and the goal's
  -- `Category.{v, u} C` are one sort.
  let inferred := typeParamLevels info.type
  let placeholders := info.levelParams.mapIdx fun i p =>
    if inferred.contains p then some (Name.mkSimple s!"_ir_l{i}") else none
  let keyLevels := (levels.zip placeholders).map fun
    | (_, some placeholder) => Level.param placeholder
    | (l, none) => l
  let interp : Interp :=
    { levelParams := placeholders.filterMap id, value := .const n keyLevels }
  let id ← tyconId (.global n keyLevels) fun _ =>
    pure { name := n.toString, arity := args.size, interp }
  return .con id (← args.toList.mapM reifyType)

/-- The sort of a class-dependent type with its instance arguments erased
(`vampire.irEraseInstanceSorts`): `@MulAction G α inst` becomes the sort
`MulAction(G, α)`, whose meaning `fun G α m => @MulAction G α m` takes the
instance as a trailing erased parameter (`Interp.erased`). The sort then does
not depend on a term, so a fact quantified over the instance stays
polymorphic; interpretation recovers the instance by unification. `none` when
`e` has no instance argument, or when a remaining argument is not a type. -/
partial def erasedInstanceSort? (e : Expr) : ReifyM (Option Ty) := do
  let ctx ← read
  let .const _ _ := e.getAppFn | return none
  if ← isProp e then return none
  let args := e.getAppArgs
  let mut positions : Array Nat := #[]
  for h : i in [:args.size] do
    let argType ← instantiateMVars (← inferType args[i])
    if (← isClass? argType).isSome then
      -- The instance's class may mention types, not terms of the fact.
      if argType.hasAnyFVar ctx.bound.contains then return none
      positions := positions.push i
    else if args[i].hasAnyFVar ctx.bound.contains then return none
    else
      -- Every other argument is a type: the sort's parameters.
      let .sort l ← whnfD argType | return none
      if l.isZero then return none
  if positions.isEmpty then return none
  let types ← positions.mapM fun i => do instantiateMVars (← inferType args[i]!)
  -- The instances, for the annotations of a declaration's type; their own
  -- sorts are not recorded.
  let insts? ← if ctx.annotations?.isNone then pure none else
    try
      withReader (fun c => { c with annotations? := none }) do
        some <$> positions.toList.mapM fun i => reifyTerm args[i]!
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      pure none
  -- A later instance's class may mention an earlier instance (`Module R M`
  -- after `Semiring R`), which becomes its local.
  let decls := types.mapIdx fun j type =>
    (Name.mkSimple s!"inst{j}", BinderInfo.instImplicit, fun (earlier : Array Expr) =>
      pure <| type.replace fun t =>
        (positions.extract 0 j).findIdx? (args[·]! == t) |>.map (earlier[·]!))
  withLocalDecls decls fun locals => do
    let mut erasedArgs := args
    for (i, x) in positions.zip locals do erasedArgs := erasedArgs.set! i x
    let body := mkAppN e.getAppFn erasedArgs
    let erased := locals.map (·.fvarId!)
    -- The type parameters, as for an atom sort; the instances come last.
    let vars ← (collectFVars {} body).fvarIds.filterM fun x => do
      if erased.contains x then return false
      if ctx.tyVars.contains x then return true
      if ctx.bound.contains x then return false
      let .sort l ← whnfD (← x.getType) | return false
      return !l.isZero
    -- A local term other than the erased instances fixes the sort's meaning;
    -- one that depends on a type parameter cannot be kept fixed.
    for y in (collectFVars {} body).fvarIds do
      if erased.contains y || vars.contains y then continue
      if (← instantiateMVars (← y.getType)).hasAnyFVar vars.contains then return none
    let (key, levelParams) ← canonicalKey (vars ++ erased) body
    -- The sorts of the erased parameters over the sort's parameters, each in
    -- the scope of the earlier ones (`MulAction(G, A)` takes a `Monoid(G)`).
    let recorded ← IO.mkRef #[]
    let erasedTypes ← try
        withReader (fun c => { c with tyVars := vars, bound := #[], boundTys := #[],
                                      annotations? := some recorded }) do
          let mut tys := #[]
          for j in [:locals.size] do
            let ty ← withReader (fun c => { c with bound := erased.extract 0 j, boundTys := tys }) do
              reifyType (← inferType locals[j]!)
            tys := tys.push ty
          pure (some tys.toList)
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        pure none
    let some erasedTypes := erasedTypes | return none
    let erasedAnnotations ← recorded.get
    let id ← tyconId (.expr key) fun _ => do
      pure { name := ← hint key, arity := vars.size, erasedTypes, erasedAnnotations,
             interp := { levelParams, value := key, erased := erased.size } }
    let ty := .con id (← vars.toList.mapM fun x => do
      if ctx.tyVars.contains x then return .var (← tyVarIndex x)
      reifyType (.fvar x))
    if let (some ref, some insts) := (ctx.annotations?, insts?) then
      ref.modify (·.push (ty, insts))
    -- Keep replay's default interpretations of the base sorts when enriching.
    -- Explicit declaration annotations above are still recorded for new facts.
    if id < (← get).frozenTycons then return some ty
    -- The instances of a ground occurrence, for occurrences without annotation.
    let instances := positions.map (args[·]!)
    if instances.all fun inst => !inst.hasExprMVar &&
        !inst.hasAnyFVar fun x => ctx.bound.contains x || ctx.tyVars.contains x then
      let .con _ tyArgs := ty | return some ty
      let key := (id, tyArgs)
      let tms? ← try
          withReader (fun c => { c with annotations? := none }) do
            some <$> instances.toList.mapM reifyTerm
        catch ex =>
          if ex.isInterrupt || ex.isRuntime then throw ex
          pure none
      modify fun s =>
        let recorded := match s.sig.groundInstances[key]?, tms? with
          | none, tms? => tms?
          | some (some earlier), some tms => if earlier == tms then some earlier else none
          | _, _ => none
        { s with sig.groundInstances := s.sig.groundInstances.insert key recorded }
    return some ty

/-- An opaque type, abstracted over the type variables it mentions. -/
partial def atomType (e : Expr) : ReifyM Ty := do
  let ctx ← read
  if e.hasAnyFVar ctx.bound.contains then
    unsupported m!"type {e} depends on a bound term variable"
  if ctx.structuralTypesOnly then unsupported m!"type {e} has no structural IR schema"
  if e.hasExprMVar then unsupported m!"type {e} contains metavariables"
  -- Abstract over the type variables and the local types it mentions, in
  -- order of occurrence: `(a b : α) → Decidable (a = b)` is the same sort
  -- whether `α` is a lemma's type variable or the goal's local type.
  let vars ← (collectFVars {} e).fvarIds.filterM fun x => do
    if ctx.tyVars.contains x then return true
    -- A local type on its own is the atom (no abstraction over itself).
    if ctx.bound.contains x || e.isFVar then return false
    let .sort l ← whnfD (← x.getType) | return false
    return !l.isZero
  -- A type that another free variable of `e` depends on cannot be abstracted
  -- alone: `fun A M => @AddChar A instA M instM` would leave `instA : AddMonoid A`
  -- out of scope. Such a local type stays fixed, and the sort is ground at it.
  let mut vars := vars
  repeat
    let fixed ← (collectFVars {} e).fvarIds.filterM fun y => return !vars.contains y
    let mut dependedOn : Array FVarId := #[]
    for y in fixed do
      let type ← instantiateMVars (← y.getType)
      for x in vars do
        if type.containsFVar x && !dependedOn.contains x then dependedOn := dependedOn.push x
    if dependedOn.isEmpty then break
    if let some x := dependedOn.find? ctx.tyVars.contains then
      unsupported m!"type {e} fixes a local that depends on its type variable {Expr.fvar x}"
    vars := vars.filter (!dependedOn.contains ·)
  let (key, levelParams) ← canonicalKey vars e
  -- A ground sort may be an existing family at concrete types: the goal's
  -- `(a b : ℕ) → Decidable (a = b)` is the lemmas' `DecidableEq α` at `ℕ`.
  if vars.isEmpty then
    if let some (id, args) ← familyInstance? key then
      return .con id (← args.toList.mapM reifyType)
  -- Opaque sorts are identified up to instances: `Submodule F F inst …` is
  -- one sort whichever instance path spells `inst`.
  let key ← sameSort key vars.size
  let id ← tyconId (.expr key) fun _ => do
    pure { name := ← hint key, arity := vars.size, interp := { levelParams, value := key } }
  return .con id (← vars.toList.mapM fun x => do
    if ctx.tyVars.contains x then return .var (← tyVarIndex x)
    reifyType (.fvar x))

/-- Translate a Lean term (including propositions). -/
partial def reifyTerm (e : Expr) : ReifyM Tm := do
  let e := e.consumeMData
  let normal := withFallback (do
    let term ← structuralTerm e
    if e.isApp then validateApplication term else pure term) (atomTerm e)
  if e.isForall || e.isAppOf ``Exists then
    let ctx ← read
    if !ctx.config.namedQuantifiers.isEmpty &&
        ctx.config.namedQuantifiers.contains (quantifierKey e ctx.bound.contains) then
      return ← withFallback (atomTermCore e #[]) normal
  normal

partial def structuralTerm (e : Expr) : ReifyM Tm := do
  match e with
  | .fvar x =>
    if let some i ← boundIndex? x then return .bvar i
    atomTerm e
  | .lam n d b bi =>
    -- An eta-expanded instance of a class family (`fun a b => inst a b` for
    -- `DecidableEq α`, as elaboration leaves it) is the instance: the family
    -- is an opaque sort, whose elements are not functions.
    let reduced := e.eta
    if reduced != e && !reduced.isLambda then
      if (← isClass? (← inferType e)).isSome then return ← reifyTerm reduced
    let ty ← reifyType d
    withBound n bi d ty fun x => return .lam ty (← reifyTerm (b.instantiate1 x))
  | .forallE n d b bi =>
    unless ← isProp e do unsupported m!"type {e} used as a term"
    -- A non-dependent proof binder is an implication; a dependent one
    -- quantifies over the proofs of `d`, an atomic sort.
    if (← isProp d) && !b.hasLooseBVars then
      return Tm.mkAppN (.builtin .imp []) #[← reifyTerm d, ← reifyTerm b]
    let ty ← reifyType d
    withBound n bi d ty fun x => do
      return .app (.builtin .all [ty]) (.lam ty (← reifyTerm (b.instantiate1 x)))
  | .letE _ _ value body _ => reifyTerm (body.instantiate1 value)
  | .app .. | .const .. => reifyApp e
  | _ => unsupported m!"unsupported term {e}"

/-- The maximal data terms inside a type that mention variables: `f '' s` in
`Set.Elem (f '' s)`, `s` in `↑s`. Not types, proofs or instances, and nothing
under a binder. A type with such a subterm depends on terms, which an IR sort
cannot. -/
partial def termsInType (t : Expr) : MetaM (Array Expr) := do
  let t := t.consumeMData
  if t.hasLooseBVars || t.hasExprMVar || !t.hasFVar then return #[]
  unless ← isType t do
    if ← isProof t then return #[]
    if (← isClass? (← inferType t)).isSome then return #[]
    return #[t]
  -- Keep applications such as `List.reverse` structural at a quotient sort.
  -- Its named relation is part of the sort. Its arguments can still carry
  -- term indices, as can the carrier.
  if t.isAppOfArity ``Quot 2 then
    if let some (_, args) ← quotientRelation? t.appArg! then
      return ← args.foldlM (fun acc a => return acc ++ (← termsInType a))
        (← termsInType t.appFn!.appArg!)
  match t with
  | .app .. => t.getAppArgs.foldlM (fun acc a => return acc ++ (← termsInType a)) #[]
  | _ => return #[]

/-- The number of arguments a term of IR type `ty` takes. -/
partial def arrowCount : Ty → Nat
  | .arrow _ c => arrowCount c + 1
  | _ => 0

/-- Fail (`unsupported`) unless a head of IR type `ty` takes `n` arguments.
An instance of a class family (`DecidableEq α`, the opaque sort
`(a b : α) → Decidable (a = b)`) applied to elements is no IR application;
the caller then translates the whole application `e` as one atom. -/
partial def expectArrows (ty : Ty) (n : Nat) (e : Expr) : ReifyM Unit := do
  if arrowCount ty < n then
    unsupported m!"{e} applies a term of non-function type to {n} arguments"

/-- For an application of a *constructor alias*, a definition whose value is
a constructor applied to its own parameters (`WithTop.some := fun {α} =>
@Option.some α`), the application of the constructor. The alias and the
constructor are then one symbol, as their types are one sort (`reifyType`
reads `WithTop α` as `Option α`). -/
partial def constructorAlias? (n : Name) (levels : List Level) (args : Array Expr) :
    MetaM (Option Expr) := do
  let some (.defnInfo info) := (← getEnv).find? n | return none
  let rec strip : Expr → Nat → Expr × Nat
    | .lam _ _ b _, k => strip b (k + 1)
    | .mdata _ b, k => strip b k
    | b, k => (b, k)
  let (body, k) := strip info.value 0
  let .const ctor _ := body.getAppFn | return none
  unless (← getEnv).find? ctor |>.any (·.isCtor) do return none
  unless body.getAppArgs.all (·.isBVar) && k ≤ args.size do return none
  let value := info.value.instantiateLevelParams info.levelParams levels
  return some (value.beta args)

partial def reifyApp (e : Expr) : ReifyM Tm := do
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  -- A proof is one atom: split into a function and its arguments
  -- (`ne_nil_of_mem α a l` applied to `ha`), the function's type would be a
  -- proposition, an opaque sort rather than a function type.
  if ← isProof e then return ← atomTerm e
  -- With opaque sets, a set applied to an element is membership, whatever
  -- the head of the set expression: `s x`, `Set.univ x`, `sᶜ x`.
  if (← read).config.opaqueSets then
    let mut type ← instantiateMVars (← inferType fn)
    for i in [:args.size] do
      if type.isAppOf `Set && i < args.size then
        let set := mkAppN fn (args.extract 0 i)
        let membership ← mkAppM ``Membership.mem #[set, args[i]!]
        return Tm.mkAppN (← reifyTerm membership) (← (args.extract (i + 1) args.size).mapM reifyTerm)
      let .forallE _ _ body _ ← whnf type | break
      type ← instantiateMVars (body.instantiate1 args[i]!)
  -- With opaque sets, a predicate where a set is expected (`x ∈ fun y => …`,
  -- as definition unfolding leaves `spectrum R a`) is the set `{y | …}`,
  -- definitionally: otherwise the application is ill-typed in the IR.
  if (← read).config.opaqueSets && fn.isConst then
    let mut type ← instantiateMVars (← inferType fn)
    let mut wrapped := args
    let mut changed := false
    for i in [:args.size] do
      let .forallE _ domain body _ ← whnf type | break
      if domain.isAppOfArity `Set 1 && !domain.hasLooseBVars then
        let argType ← instantiateMVars (← inferType args[i]!)
        if !argType.isAppOf `Set then
          if let .forallE .. ← whnfR argType then
            let builder := if (← getEnv).contains `Set.ofPred then `Set.ofPred else `setOf
            wrapped := wrapped.set! i (← mkAppM builder #[args[i]!])
            changed := true
      type ← instantiateMVars (body.instantiate1 args[i]!)
    if changed then return ← reifyTerm (mkAppN fn wrapped)
  match fn with
  | .const n levels =>
    if let some t ← builtinApp? n args then return t
    if let some ctorApp ← constructorAlias? n levels args then return ← reifyTerm ctorApp
    -- A type argument that depends on terms (`Nonempty ↑(f '' s)`): one atom
    -- over those terms, the same for a bound `s` in a lemma, and over the
    -- other data it applies (`liftableData`).
    -- If every index is fixed, keep the ordinary application. Hiding
    -- `(S * T) x` in a symbol for `fun x => (S * T) x` would prevent
    -- congruence from using an equality between the two map products.
    if ← args.anyM (fun a => do
        if a.hasLooseBVars || !(← isType a) then return false
        return !(← (← termsInType a).allM fixedIndex)) then
      return ← atomTerm e (liftData := true)
    if let some t ← specializedApp? fn args then return t
    withFallback (do
        let id ← globalConst n levels
        let decl := (← get).sig.consts[id]!
        if args.size < decl.tyParams then
          unsupported m!"{n} is applied to fewer than {decl.tyParams} type arguments"
        let tys ← (args.extract 0 decl.tyParams).toList.mapM reifyType
        let rest ← (args.extract decl.tyParams args.size).mapM reifyTerm
        expectArrows (decl.type.subst tys.toArray) rest.size e
        validateApplication (Tm.mkAppN (.const id tys) rest))
      (prefixAtom fn args (if (← read).config.checkApplications then 0 else 1))
  | .lam .. => reifyTerm e.headBeta
  | _ =>
    -- Bound variables, local constants and other heads: translate the head on
    -- its own, so that its applications share one symbol.
    let head ← structuralTerm fn
    let ctx ← read
    if let .ok ty := (← get).sig.inferTm ctx.tyVars.size ctx.boundTys.reverse.toList head then
      expectArrows ty args.size e
    return Tm.mkAppN head (← args.mapM reifyTerm)

/-- For a constant without a polymorphic IR signature (for example one with
dependent parameters, like a structure projection `@op P Q r n`), atomize the
shortest proper prefix `@op P Q` whose type the IR can express, and apply it to
the remaining arguments. All applications then share one function symbol,
instead of each becoming its own atom. Fails if no proper prefix works; the
caller then atomizes the whole application. -/
partial def prefixAtom (fn : Expr) (args : Array Expr) (k : Nat) : ReifyM Tm := do
  unless k < args.size do unsupported m!"no prefix of {fn} has an IR type"
  -- Only split before an explicit argument: implicit and instance arguments
  -- are determined by the earlier ones and belong to the symbol.
  let info ← getFunInfoNArgs fn args.size
  unless info.paramInfo[k]?.all (·.binderInfo.isExplicit) do
    return ← prefixAtom fn args (k + 1)
  withFallback (do
      let head ← atomTerm (mkAppN fn (args.extract 0 k))
      let rest ← (args.extract k args.size).mapM reifyTerm
      let ctx ← read
      if let .ok ty := (← get).sig.inferTm ctx.tyVars.size ctx.boundTys.reverse.toList head then
        expectArrows ty rest.size (mkAppN fn args)
      validateApplication (Tm.mkAppN head rest))
    (prefixAtom fn args (k + 1))

/-- `@f τ… inst… x…` with closed instance arguments as the symbol
`@f τ… inst…` applied to `x…` (see `ReifyConfig.specializeInstances`). The
prefix ends at the last instance argument and must contain no explicit
argument, no bound variable and no type variable. `none` if the application does not qualify or
the prefix has no IR type. -/
partial def specializedApp? (fn : Expr) (args : Array Expr) : ReifyM (Option Tm) := do
  let ctx ← read
  unless ctx.config.specializeInstances do return none
  let info ← getFunInfoNArgs fn args.size
  let some last := (List.range args.size).reverse.find? fun i =>
      info.paramInfo[i]?.any (·.binderInfo.isInstImplicit)
    | return none
  for i in [:last + 1] do
    if info.paramInfo[i]?.any (·.binderInfo.isExplicit) then return none
    if ctx.bound.any args[i]!.containsFVar then return none
    -- Ground prefixes only: a polymorphic fact meets ground ones by
    -- monomorphization (`IR/Instances`), and a symbol keyed on `List.{u}`
    -- could not be shared with one keyed on `List.{0}`.
    if ctx.tyVars.any args[i]!.containsFVar then return none
  try
    let head ← atomTerm (mkAppN fn (args.extract 0 (last + 1)))
    let rest ← (args.extract (last + 1) args.size).mapM reifyTerm
    return some (Tm.mkAppN head rest)
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none

/-- Recognize logical constants. Partial applications are eta-expanded. -/
partial def builtinApp? (n : Name) (args : Array Expr) : ReifyM (Option Tm) := do
  let spec? : Option (Builtin × Bool × List Nat) := match n with
    | ``True => some (.true, false, [])
    | ``False => some (.false, false, [])
    | ``Not => some (.not, false, [0])
    | ``And => some (.and, false, [0, 1])
    | ``Or => some (.or, false, [0, 1])
    | ``Iff => some (.iff, false, [0, 1])
    | ``Eq => some (.eq, true, [1, 2])
    | ``Exists => some (.ex, true, [1])
    | ``ite => some (.ite, true, [1, 3, 4])
    | _ => none
  -- With opaque sets, an equation with a set on one side is an equation of
  -- sets: a predicate on the other side (`fun x => …`, as definition
  -- unfolding may leave it) is the set `{x | …}`, definitionally.
  if n == ``Eq && args.size == 3 && (← read).config.opaqueSets then
    let types ← #[args[1]!, args[2]!].mapM fun a => do instantiateMVars (← inferType a)
    if let some set := types.find? (·.isAppOf `Set) then
      if !args[0]!.isAppOf `Set || types.any (!·.isAppOf `Set) then
        let builder := if (← getEnv).contains `Set.ofPred then `Set.ofPred else `setOf
        let sides ← (#[args[1]!, args[2]!].zip types).mapM fun (a, t) =>
          if t.isAppOf `Set then pure a else mkAppM builder #[a]
        return some (Tm.mkAppN (.builtin .eq [← reifyType set]) (← sides.mapM reifyTerm))
  if n == ``Ne && args.size == 3 then
    let ty ← reifyType args[0]!
    return some <| .app (.builtin .not [])
      (Tm.mkAppN (.builtin .eq [ty]) #[← reifyTerm args[1]!, ← reifyTerm args[2]!])
  let some (b, hasTyArg, positions) := spec? | return none
  if b == .ite && !(← read).config.iteBuiltin then return none
  if hasTyArg && args.isEmpty then return none
  let tys ← if hasTyArg then pure [← reifyType args[0]!] else pure []
  let present := positions.filter (· < args.size)
  let termArgs ← present.toArray.mapM fun i => reifyTerm args[i]!
  let used := positions.foldl (fun m i => max m (i + 1)) (if hasTyArg then 1 else 0)
  if present.length < positions.length then
    return some (Tm.etaBuiltin b tys termArgs)
  let extra ← (args.extract used args.size).mapM reifyTerm
  return some (Tm.mkAppN (Tm.mkAppN (.builtin b tys) termArgs) extra)

/-- Declare a global constant with a polymorphic IR signature, or fail. -/
partial def globalConst (n : Name) (levels : List Level) : ReifyM Nat := do
  let info ← getConstInfo n
  let (k, determined) := typeParamPrefix info.type info.levelParams
  -- As for sorts (`globalType`), the levels that the type arguments determine
  -- are re-inferred at each use, and only the others tell symbols apart.
  let (key, levels, interp) := if determined then
      (SymKey.global n [], levels, globalInterp info true levels)
    else
      let inferred := typeParamLevels info.type
      let placeholders := info.levelParams.mapIdx fun i p =>
        if inferred.contains p then some (Name.mkSimple s!"_ir_l{i}") else none
      let keyLevels := (levels.zip placeholders).map fun
        | (_, some placeholder) => Level.param placeholder
        | (l, none) => l
      (.global n keyLevels, keyLevels,
        ({ levelParams := placeholders.filterMap id, value := .const n keyLevels } : Interp))
  if let some id := (← get).constIds[key]? then return id
  if (← get).rejectedGlobals.contains key then
    unsupported m!"{n} has no IR signature"
  try
    let type ← instantiateTypeLevelParams info.toConstantVal levels
    let decl ← forallTelescope type fun xs body => do
      let tyVars := (xs.extract 0 k).map (·.fvarId!)
      let params := xs.extract k xs.size
      let paramIds := params.map (·.fvarId!)
      withReader (fun c => { c with tyVars, bound := #[], boundTys := #[] }) do
        -- With instance-erased sorts, a type may depend on the instance
        -- parameters: `[MulAction α β]` after `[Monoid α]`, `Subgroup G inst`.
        let erased := (← read).config.erasedInstances
        let instanceParams ← if erased then
            params.filterM fun x => return (← isClass? (← x.fvarId!.getType)).isSome
          else pure #[]
        let dependent (e : Expr) : Bool :=
          e.hasAnyFVar fun y => paramIds.contains y && !instanceParams.contains (.fvar y)
        -- The instances of the erased sorts are recorded over the earlier
        -- parameters, bound as the IR binders of the arrows.
        let recorded ← IO.mkRef #[]
        let annotated (j : Nat) (domains : Array Ty) (x : ReifyM Ty) : ReifyM Ty :=
          if erased then
            withReader (fun c => { c with bound := paramIds.extract 0 j, boundTys := domains,
                                          annotations? := some recorded }) x
          else x
        let mut domains := #[]
        for h : j in [:params.size] do
          let d ← params[j].fvarId!.getType
          if isTypeParamDomain d then unsupported m!"{n} has a type parameter after a term parameter"
          if dependent d || (!erased && d.hasAnyFVar paramIds.contains) then
            unsupported m!"{n} has a dependent parameter"
          if ← isProp d then unsupported m!"{n} has a proof parameter"
          domains := domains.push (← annotated j domains (reifyType d))
        if dependent body || (!erased && body.hasAnyFVar paramIds.contains) then
          unsupported m!"{n} has a dependent result type"
        let result ← annotated params.size domains (reifyType body)
        pure { name := n.toString, tyParams := k, type := Ty.arrows domains.toList result,
               interp := some interp, annotations := ← recorded.get : ConstDecl }
    constId key fun _ => pure decl
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    modify fun s => { s with rejectedGlobals := s.rejectedGlobals.insert key }
    throw ex

/-- The largest subterms of `root` (not `root` itself, nothing under a binder)
that are data mentioning free variables, with a type that mentions none of
`avoid` and depends on no term: neither types, proofs nor instances, and not a
bound variable, over which `atomTermCore` abstracts anyway. -/
partial def liftableData (root : Expr) (avoid : Array Expr) : ReifyM (Array Expr) := do
  let ctx ← read
  let rec visit (t : Expr) (acc : Array Expr) : ReifyM (Array Expr) := do
    let t := t.consumeMData
    if t.hasLooseBVars || t.hasExprMVar || !t.hasFVar || avoid.contains t then return acc
    if t.isFVar && (ctx.bound.contains t.fvarId! || ctx.tyVars.contains t.fvarId!) then return acc
    -- `none`: neither lifted nor searched (types, proofs, instances, type
    -- families); `some false`: searched below.
    let liftable? ← try
        if t == root then pure (some false)
        else if (← isType t) || (← isProof t) then pure none
        else
          let type ← Core.betaReduce (← instantiateMVars (← inferType t))
          if (← isClass? type).isSome then pure none
          else if ← pure type.isForall <&&> forallTelescopeReducing type fun _ b => pure b.isSort then
            pure none
          else pure (some (!type.isSort &&
            !(type.find? (avoid.contains ·)).isSome && (← termsInType type).isEmpty &&
            !type.hasAnyFVar ctx.bound.contains))
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        pure (some false)
    let some liftable := liftable? | return acc
    if liftable then return if acc.contains t then acc else acc.push t
    unless t.isApp do return acc
    let mut acc := acc
    if !t.getAppFn.isConst then acc ← visit t.getAppFn acc
    for arg in t.getAppArgs do acc ← visit arg acc
    return acc
  visit root #[]

/-- An atom, with the proofs among the direct arguments of an application
generalized: `@invFun α β ⟨a⟩` is the atom `fun h => @invFun α β h` applied
to the proof, so that it is the same symbol as `@invFun α β h` under a bound
`h : Nonempty α` in a lemma (`atomTermCore` abstracts over the generalized
proofs as over bound variables). Proofs of one proposition are one symbol, so
nothing is lost. -/
partial def atomTerm (e : Expr) (liftData : Bool := false) : ReifyM Tm := do
  if !e.isApp || (← isProof e) then return ← atomTermCore e #[]
  let args := e.getAppArgs
  -- The subterms to generalize: proofs among the direct arguments, and the
  -- data terms inside type arguments (`f '' s` in `Nonempty ↑(f '' s)`).
  let mut generalize : Array Expr := #[]
  let mut sawTerm := false
  let mut liftData := liftData
  for arg in args do
    if arg.hasLooseBVars || arg.hasExprMVar then continue
    if !arg.isFVar && (← isProof arg) then
      generalize := generalize.push arg
    else if ← isType arg then
      -- A type after a term can leave no usable prefix. Preserve the data
      -- argument of `IsLocalization S A`, for example, so equality on S
      -- still acts on the fallback predicate.
      if sawTerm then liftData := true
      for t in ← termsInType arg do
        unless generalize.contains t do generalize := generalize.push t
    else
      sawTerm := true
  -- Not a subterm that the type of another free variable of the application
  -- mentions (the relation of `f : α ≃o β` in `⇑f`): generalized, `f` would
  -- no longer fit.
  let mut fvarTypes : Array Expr := #[]
  for y in (collectFVars {} e).fvarIds do
    let t ← instantiateMVars (← y.getType)
    -- Also unfolded: `α ≃o β` is `RelIso (· ≤ ·) (· ≤ ·)`.
    fvarTypes := fvarTypes.push t |>.push (← Core.betaReduce (← whnfR t))
  -- With `liftData`, also the largest data subterms whose types do not depend
  -- on those terms (`x : K` in `A.valuation x < 1`, the sort `A.ValueGroup`
  -- depending on `A`): the atom is then a function of them, `c(A, x)`, and
  -- an equation `x = y` still relates `c(A, x)` and `c(A, y)`.
  if liftData then
    for u in ← liftableData e generalize do
      unless generalize.contains u do generalize := generalize.push u
  generalize := generalize.filter fun u =>
    !fvarTypes.any fun t => (t.find? (· == u)).isSome
  if generalize.isEmpty then return ← atomTermCore e #[]
  let rec go (j : Nat) (e' : Expr) (extra : Array (FVarId × Expr)) : ReifyM Tm := do
    if h : j < generalize.size then
      let original := generalize[j]
      let type ← inferType original
      withLocalDeclD `h type fun x =>
        go (j + 1) (e'.replace fun y => if y == original then some x else none)
          (extra.push (x.fvarId!, original))
    else
      -- Only if the application still type-checks with the subterms
      -- generalized (a later argument's type may mention a proof), and the
      -- result does not depend on them; otherwise the plain atom.
      let mine (x : FVarId) := extra.any (·.1 == x)
      let independent ← (try
          pure !(← instantiateMVars (← inferType e')).hasAnyFVar mine
        catch _ => pure false)
      if ← (try Meta.isTypeCorrect e' catch _ => pure false) then
        if independent then
          -- No symbol created under the generalized locals may mention them.
          let saved ← get
          try
            let tm ← atomTermCore e' extra
            let sig := (← get).sig
            let leaked := sig.consts.any (fun c => c.interp.any (·.value.hasAnyFVar mine)) ||
              sig.tycons.any (fun t => t.interp.value.hasAnyFVar mine)
            unless leaked do return tm
            set saved
          catch ex =>
            if ex.isInterrupt || ex.isRuntime then throw ex
            set saved
      atomTermCore e #[]
  go 0 e #[]

/-- Abstract `e` over the bound and type variables it mentions (and the
generalized proofs `extra`) and declare the result as a constant. Fails only
if the type of `e` has no IR translation. -/
partial def atomTermCore (e : Expr) (extra : Array (FVarId × Expr)) : ReifyM Tm := do
  let ctx ← read
  if e.hasExprMVar then unsupported m!"term {e} contains metavariables"
  -- Abstract over the bound variables the term mentions, and over local
  -- instance variables: `@IsCompl α (toPartialOrder inst) (toBoundedOrder inst)`
  -- must be the same symbol whether `inst` is bound (in a lemma) or a local
  -- instance (in the goal). In order of first occurrence, so that both give
  -- the same abstraction.
  let occurring := (collectFVars {} e).fvarIds
  let localInstances ← if e.isFVar then pure #[] else
    occurring.filterM fun x => do
      if ctx.bound.contains x || ctx.tyVars.contains x then return false
      return (← isClass? (← instantiateMVars (← x.getType))).isSome
  -- Not an instance that the type of another free variable of the atom
  -- mentions (`f : α ≃o β` over `[LE α]` in `⇑f`): abstracted, `f` would
  -- escape its scope.
  let localInstances ← localInstances.filterM fun x => do
    for y in occurring do
      if y == x || ctx.bound.contains y || localInstances.contains y then continue
      let t ← instantiateMVars (← y.getType)
      if t.containsFVar x || (← whnfR t).containsFVar x then return false
    return true
  let generalized := extra.map (·.1)
  let xs := occurring.filter fun x =>
    ctx.bound.contains x || localInstances.contains x || generalized.contains x
  -- Only if the atom's type stays non-dependent: a proof argument whose type
  -- mentions the instance (`SemilatticeInf.mk inst p₁ p₂`) would make it depend.
  let dependent (xs : Array FVarId) : MetaM Bool := do
    let mut t ← inferType (← mkLambdaFVars (xs.map .fvar) e)
    for _ in xs do
      let .forallE _ _ b _ ← whnf t | return true
      if b.hasLooseBVars then return true
      t := b
    return false
  let xs ← if !localInstances.isEmpty && (← dependent xs) then
      pure (xs.filter (!localInstances.contains ·))
    else pure xs
  let type ← instantiateMVars (← inferType e)
  let body ← mkLambdaFVars (xs.map .fvar) e
  -- Type parameters of the atom: the type variables and, as for opaque
  -- sorts, the local types it mentions, in order of first occurrence, so that
  -- `@invFun α β h` is the same symbol whether `α` is a lemma's type variable
  -- or the goal's local type.
  let isLocalType (x : FVarId) : MetaM Bool := do
    if ctx.bound.contains x || ctx.tyVars.contains x || generalized.contains x then return false
    if e == .fvar x then return false
    let .sort l ← whnfD (← instantiateMVars (← x.getType)) | return false
    return !l.isZero
  let occurringFVars := (collectFVars (collectFVars {} body) type).fvarIds.foldl
    (fun acc x => if acc.contains x then acc else acc.push x) #[]
  -- A local type can only be abstracted if no other free variable of the
  -- key depends on it (`f : α → β` in `fun α β => f` would escape its scope).
  let mut freeTypes : Array Expr := #[]
  for y in occurringFVars do
    unless ctx.tyVars.contains y do freeTypes := freeTypes.push (← instantiateMVars (← y.getType))
  let mut vars : Array FVarId := #[]
  for x in occurringFVars do
    if ctx.tyVars.contains x then vars := vars.push x
    else if (← isLocalType x) && !freeTypes.any (·.containsFVar x) then vars := vars.push x
  let locals := vars.filter (!ctx.tyVars.contains ·)
  let (key, _) ← canonicalKey vars body
  -- A ground term may be an existing parametric atom at concrete arguments
  -- (a lemma's numeral at `ℤ`); then it is that atom applied, so that an
  -- equation between it and another spelling relates the lemma's symbol.
  if vars.isEmpty && xs.isEmpty && !(← get).constIds.contains (.expr key) && !(← isProof e) then
    if let some (id, tyArgs, termArgs) ← atomFamilyInstance? key then
      let tys ← tyArgs.toList.mapM reifyType
      -- Only an instance the family's IR type can take: an instance family
      -- (`DecidableEq α`) is an opaque sort, not a function of its elements.
      if let some decl := (← get).sig.consts[id]? then
        if arrowCount (decl.type.subst tys.toArray) ≥ termArgs.size then
          return Tm.mkAppN (.const id tys) (← termArgs.mapM reifyTerm)
  -- Proofs of one proposition are one symbol (proof irrelevance): another
  -- proof of `l ≠ []` must not make `l.getLast h` a different term.
  let key ← if ← isProof e then sameProof key else sameAtom key vars.size
  let extended := ctx.tyVars ++ locals
  let (result, domains) ← withReader (fun c => { c with tyVars := extended }) do
    let result ← reifyType type
    let domains ← xs.mapM fun x => do
      match ctx.bound.findIdx? (· == x) with
      | some i =>
        -- The bound variable's IR type was reified with the local types
        -- ground; the atom abstracts over them (`fun R [self : MulZeroClass R]
        -- => (0 : R)`), so its domain must too, or the atom at `ℤ` would take
        -- the goal's `MulZeroClass R`.
        if locals.isEmpty then pure ctx.boundTys[i]!
        else withFallback (reifyType (← instantiateMVars (← x.getType))) (pure ctx.boundTys[i]!)
      | none => reifyType (← instantiateMVars (← x.getType))
    return (result, domains)
  let rename := extended.mapIdx fun i x => match vars.findIdx? (· == x) with
    | some j => Ty.var j
    | none => Ty.var i
  let type := (Ty.arrows domains.toList result).subst rename
  let id ← constId (.expr key) fun _ => do
    pure { name := ← hint key, tyParams := vars.size, type, interp := some (atomInterp key)
           opaqueApplication := e.isApp }
  let tyArgs ← vars.toList.mapM fun x => do
    if ctx.tyVars.contains x then return .var (← tyVarIndex x) else reifyType (.fvar x)
  let args ← xs.mapM fun x => do
    if let some (_, proof) := extra.find? (·.1 == x) then return ← reifyTerm proof
    match ← boundIndex? x with
    | some i => pure (Tm.bvar i)
    | none => reifyTerm (.fvar x)
  return Tm.mkAppN (.const id tyArgs) args

end

end Reify

/-- Reify a closed Lean proposition. Leading `∀ α : Sort u` binders become
the fact's type parameters. -/
partial def reifyFact (name : Name) (role : Role) (statement : Expr)
    (proof? : Option Expr := none) : ReifyM Fact := do
  let statement ← instantiateMVars statement
  unless ← isProp statement do
    throwError "IR reification: {name} is not a proposition: {statement}"
  let rec go (e : Expr) (tyVars : Array FVarId) (params : Array (Name × Expr)) :
      ReifyM Fact := do
    match e.consumeMData with
    | .forallE n d b bi =>
      if Reify.isTypeParamDomain d then
        return ← withLocalDecl n bi d fun x =>
          go (b.instantiate1 x) (tyVars.push x.fvarId!) (params.push (n, Reify.cleanType d))
    | _ => pure ()
    let body ← withReader (fun c => { c with tyVars, bound := #[], boundTys := #[] })
      (Reify.reifyTerm e)
    return { name, role, tyParams := params, body, statement, proof? }
  go statement #[] #[]

end VampireHammer.IR
