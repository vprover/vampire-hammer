import VampireHammer.IR.Instances
import VampireHammer.Lemma

/-! Proof-producing relativization of indexed domains. A finite index domain uses
natural numbers with a bound. Other single-index families use a padded packed
carrier: even if every fiber is empty, the carrier has one point, and the guard
rejects that point. -/

namespace VampireHammer.GuardedCarrier

theorem forall_fin {n : Nat} (p : Fin n → Prop) :
    (∀ x, p x) = ∀ k (h : k < n), p ⟨k, h⟩ :=
  propext ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.val k.isLt⟩

theorem exists_fin {n : Nat} (p : Fin n → Prop) :
    (∃ x, p x) = ∃ k, ∃ h : k < n, p ⟨k, h⟩ :=
  propext ⟨fun ⟨k, h⟩ => ⟨k.val, k.isLt, h⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩

theorem fin_zero_bound (k : Nat) : ¬ k < 0 := Nat.not_lt_zero k

theorem fin_one_bound (k : Nat) : (k < 1) = (k = 0) :=
  propext ⟨fun h => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),
    fun h => h ▸ Nat.zero_lt_succ 0⟩

theorem fin_literal_val {n : Nat} [NeZero n] (k : Nat) :
    (@OfNat.ofNat (Fin n) k inferInstance).val = k % n := rfl

/-- Predicates extended by false outside the finite domain. -/
def holdsFin {n : Nat} {p : Fin n → Prop} (k : Nat) : Prop :=
  ∃ h : k < n, p ⟨k, h⟩

def holdsFinAt (p : (n : Nat) → Fin n → Prop) (n k : Nat) : Prop :=
  holdsFin (p := p n) k

theorem app_holdsFin {n : Nat} (p : Fin n → Prop) (x : Fin n) :
    p x = holdsFin (p := p) x.val :=
  propext ⟨fun h => ⟨x.isLt, h⟩, fun ⟨_, h⟩ => h⟩

theorem app_holdsFinAt (p : (n : Nat) → Fin n → Prop) (n : Nat) (x : Fin n) :
    p n x = holdsFinAt p n x.val :=
  app_holdsFin (p n) x

universe u v

def Carrier {α : Sort u} (β : α → Sort v) := PSum (PSigma β) PUnit.{1}

instance {α : Sort u} {β : α → Sort v} : Inhabited (Carrier β) :=
  ⟨PSum.inr PUnit.unit⟩

def pack {α : Sort u} {β : α → Sort v} (i : α) (x : β i) : Carrier β :=
  PSum.inl ⟨i, x⟩

def valid {α : Sort u} {β : α → Sort v} (i : α) : Carrier β → Prop
  | .inl p => p.1 = i
  | .inr _ => False

def decode {α : Sort u} {β : α → Sort v} (i : α) (s : Carrier β)
    (h : valid i s) : β i :=
  match s with
  | .inl p => cast (congrArg β h) p.2
  | .inr _ => False.elim h

theorem valid_pack {α : Sort u} {β : α → Sort v} (i : α) (x : β i) :
    valid i (pack i x) := rfl

theorem decode_pack {α : Sort u} {β : α → Sort v} (i : α) (x : β i) :
    decode i (pack i x) (valid_pack i x) = x := rfl

theorem pack_decode {α : Sort u} {β : α → Sort v} (i : α) (s : Carrier β)
    (h : valid i s) : pack i (decode i s h) = s := by
  cases s with
  | inl p =>
    rcases p with ⟨j, x⟩
    change j = i at h
    subst i
    rfl
  | inr _ => exact False.elim h

theorem eq_pack {α : Sort u} {β : α → Sort v} (i : α) (x y : β i) :
    (x = y) = (pack i x = pack i y) := by
  apply propext
  constructor
  · intro h
    rw [h]
  · intro h
    exact eq_of_heq (PSigma.mk.inj (PSum.inl.inj h)).2

/-- Predicates extended by false on carrier points outside the current fiber. -/
def holds {α : Sort u} {β : α → Sort v} {i : α} {p : β i → Prop} (s : Carrier β) : Prop :=
  ∃ h : valid i s, p (decode i s h)

def holdsAt {α : Sort u} {β : α → Sort v} (p : (i : α) → β i → Prop)
    (i : α) (s : Carrier β) : Prop :=
  holds (p := p i) s

theorem app_holds {α : Sort u} {β : α → Sort v} (i : α) (p : β i → Prop) (x : β i) :
    p x = holds (p := p) (pack i x) :=
  propext ⟨fun h => ⟨valid_pack i x, h⟩, fun ⟨_, h⟩ => h⟩

theorem app_holdsAt {α : Sort u} {β : α → Sort v} (p : (i : α) → β i → Prop)
    (i : α) (x : β i) :
    p i x = holdsAt p i (pack i x) :=
  app_holds i (p i) x

universe w z

/-- A relation on two fibers, extended by false outside either domain. -/
def holdsPair {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    {i : α} {j : δ} {r : β i → γ j → Prop} (x : Carrier β) (y : Carrier γ) : Prop :=
  ∃ hx : valid i x, ∃ hy : valid j y, r (decode i x hx) (decode j y hy)

def holdsPairAt {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    {r : (i : α) → (j : δ) → β i → γ j → Prop} (i : α) (j : δ)
    (x : Carrier β) (y : Carrier γ) : Prop :=
  holdsPair (r := r i j) x y

theorem app_holdsPair {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    (i : α) (j : δ) (r : β i → γ j → Prop) (x : β i) (y : γ j) :
    r x y = holdsPair (r := r) (pack i x) (pack j y) :=
  propext ⟨fun h => ⟨valid_pack i x, valid_pack j y, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem app_holdsPairAt {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    (r : (i : α) → (j : δ) → β i → γ j → Prop) (i : α) (j : δ)
    (x : β i) (y : γ j) :
    r i j x y = holdsPairAt (r := r) i j (pack i x) (pack j y) :=
  app_holdsPair i j (r i j) x y

/-- Apply a fiber operation to a carrier argument, with the padding point as
its value on inputs outside the operation's domain. -/
noncomputable def map {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    {i : α} {j : δ} {f : β i → γ j} (s : Carrier β) : Carrier γ := by
  classical
  exact if h : valid i s then pack j (f (decode i s h)) else default

theorem map_valid {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    {i : α} {j : δ} {f : β i → γ j} (s : Carrier β) (h : valid i s) :
    valid j (map (f := f) s) := by
  unfold map
  rw [dite_eq_left h]
  exact valid_pack _ _

theorem pack_app {α : Sort u} {β : α → Sort v} {δ : Sort w} {γ : δ → Sort z}
    (i : α) (j : δ) (f : β i → γ j) (x : β i) :
    pack j (f x) = map (f := f) (pack i x) := by
  unfold map
  rw [dite_eq_left (valid_pack i x)]
  rfl

theorem forall_pack {α : Sort u} {β : α → Sort v} (i : α) (q : β i → Prop) :
    (∀ x, q x) = ∀ s (h : valid i s), q (decode i s h) :=
  propext ⟨fun h s hs => h (decode i s hs), fun h x => h (pack i x) (valid_pack i x)⟩

theorem exists_pack {α : Sort u} {β : α → Sort v} (i : α) (q : β i → Prop) :
    (∃ x, q x) = ∃ s, ∃ h : valid i s, q (decode i s h) :=
  propext ⟨fun ⟨x, h⟩ => ⟨pack i x, valid_pack i x, h⟩,
    fun ⟨s, hs, h⟩ => ⟨decode i s hs, h⟩⟩

end VampireHammer.GuardedCarrier

namespace VampireHammer.IR.GuardedCarriers

open Lean Meta VampireHammer.GuardedCarrier

/-- A structure parameter acts as an index when its last parameter is data
and occurs in a constructor field type. The constructor's result alone always
mentions its parameters, including phantom parameters. -/
private def indexedStructure (env : Environment) (name : Name) : Bool := Id.run do
  unless !Lean.isClass env name && (getStructureInfo? env name).isSome do return false
  let some ctor := getNonRecStructureCtor? env name | return false
  if ctor.numParams == 0 then return false
  let mut type := ctor.type
  for i in [:ctor.numParams] do
    let .forallE _ domain body binder := type | return false
    if i + 1 == ctor.numParams && (binder.isInstImplicit || domain.isSort || domain.isForall) then
      return false
    type := body
  for i in [:ctor.numFields] do
    let .forallE _ domain body _ := type | return false
    if domain.hasLooseBVar i then return true
    type := body
  return false

/-- `Fin` is handled separately by the native natural-number representation. -/
private def packedFamily (env : Environment) (name : Name) (arity : Nat) : Bool :=
  name != ``Fin && match env.find? name with
    | some (.inductInfo info) =>
      arity == info.numParams + info.numIndices &&
        (info.numIndices > 0 || indexedStructure env name)
    | _ => false

/-- Recognize local families and data indices recorded in inductive or
structure declarations. Ignore class dictionaries and higher-order arguments. -/
private def indexedFamily? (locals : Array FVarId) (type : Expr) : MetaM (Option (Expr × Expr × Expr × Level × Level)) := do
  let .app fn i := type | return none
  let head := fn.getAppFn
  if let .const name _ := head then
    unless packedFamily (← getEnv) name type.getAppNumArgs do return none
  else if let .fvar id := head then
    unless locals.contains id do return none
  else return none
  let .forallE _ α result info ← whnf (← inferType fn) | return none
  if info.isInstImplicit || result.hasLooseBVars then return none
  let .sort v ← whnf result | return none
  let .sort u ← whnf (← inferType α) | return none
  if v.normalize.isZero || u.normalize.isZero then return none
  let indexType ← whnfR α
  if indexType.isSort || indexType.isForall || (← isClass? α).isSome then return none
  return some (α, fn, i, u, v)

private def binder? (e : Expr) : Option (Expr × Expr × Bool) :=
  match e with
  | .forallE n d b info => some (d, .lam n d b info, false)
  | _ =>
    if e.isAppOfArity ``Exists 2 then some (e.appFn!.appArg!, e.appArg!, true)
    else none

/-- Lift only a relation whose second argument type is independent of the
first argument. Ordered index arguments remain explicit when both are given. -/
private def liftPair? (locals : Array FVarId) (predicate y : Expr)
    (second : Expr × Expr × Expr × Level × Level) : MetaM (Option Expr) := do
  let .app relation x := predicate | return none
  let some (α, β, i, u, v) ← indexedFamily? locals (← inferType x) | return none
  let .forallE _ _ result _ ← whnf (← inferType relation) | return none
  if result.hasLooseBVars then return none
  let (δ, γ, j, w, z) := second
  if let .app (.app family index₁) index₂ := relation then
    if i == index₁ && j == index₂ then
      try
        return some (← mkAppOptM ``app_holdsPairAt
          #[some α, some β, some δ, some γ, some family, some i, some j, some x, some y])
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
  return some (mkAppN (mkConst ``app_holdsPair [u, v, w, z])
    #[α, β, δ, γ, i, j, relation, x, y])

private def liftPredicate? (locals : Array FVarId) (finite : Bool) (expr : Expr) : MetaM (Option Expr) := do
  let .app predicate x := expr | return none
  if expr.isAppOf ``LT.lt || expr.isAppOf ``LE.le then return none
  let type ← inferType x
  if finite && type.isAppOfArity ``Fin 1 then
    unless ← isProp expr do return none
    let i := type.appArg!
    if let .app family j := predicate then
      if i == j then
        try return some (← mkAppM ``app_holdsFinAt #[family, i, x])
        catch e => if e.isInterrupt || e.isRuntime then throw e
    return some (mkApp3 (mkConst ``app_holdsFin) i predicate x)
  if let some second ← indexedFamily? locals type then
    unless ← isProp expr do return none
    if let some proof ← liftPair? locals predicate x second then return some proof
    let (α, β, i, u, v) := second
    if let .app family j := predicate then
      if i == j then
        try return some (← mkAppOptM ``app_holdsAt #[some α, some β, some family, some i, some x])
        catch e => if e.isInterrupt || e.isRuntime then throw e
    return some (mkAppN (mkConst ``app_holds [u, v]) #[α, β, i, predicate, x])
  return none

private def liftOperation? (locals : Array FVarId) (expr : Expr) : MetaM (Option Expr) := do
  let args := expr.getAppArgs
  let .app fn x := args[3]! | return none
  let some (α, β, i, u, v) ← indexedFamily? locals (← inferType x) | return none
  let .forallE _ _ result _ ← whnf (← inferType fn) | return none
  if result.hasLooseBVars then return none
  let [w, z] := expr.getAppFn.constLevels! | return none
  return some (mkAppN (mkConst ``pack_app [u, v, w, z])
    #[α, β, args[0]!, args[1]!, i, args[2]!, fn, x])

/-- Apply the bridge to the expression itself. This avoids higher-order pattern
matching against the original dependent body. -/
private def rewrite? (locals : Array FVarId) (finite : Bool) (expr : Expr) : MetaM (Option Expr) := do
  if let some (type, q, existential) := binder? expr then
    unless ← isProp expr do return none
    if finite && type.isAppOfArity ``Fin 1 then
      let rule := if existential then ``exists_fin else ``forall_fin
      return some (mkApp2 (mkConst rule) type.appArg! q)
    else if let some (α, β, i, u, v) ← indexedFamily? locals type then
      let rule := if existential then ``exists_pack else ``forall_pack
      return some (mkAppN (mkConst rule [u, v]) #[α, β, i, q])
  else if expr.isAppOfArity ``Eq 3 then
    let args := expr.getAppArgs
    if let some (α, β, i, u, v) ← indexedFamily? locals args[0]! then
      return some (mkAppN (mkConst ``eq_pack [u, v]) #[α, β, i, args[1]!, args[2]!])
    return none
  if expr.isAppOfArity ``pack 4 then return ← liftOperation? locals expr
  if expr.isApp && (expr.getAppFn.isFVar || expr.getAppFn.isConst) then
    return ← liftPredicate? locals finite expr
  return none

private def canMentionFamily (env : Environment) (type : Expr) : Bool :=
  if !type.isApp then false else
  match type.getAppFn with
  | .fvar _ => true
  | .const name _ => name == ``Fin || packedFamily env name type.getAppNumArgs
  | _ => false

private def mentionsFamily (env : Environment) (statement : Expr) : Bool :=
  (statement.find? fun e =>
    (binder? e).any (canMentionFamily env ∘ (·.1)) ||
      (e.isAppOfArity ``Eq 3 && canMentionFamily env e.getAppArgs[0]!)).isSome

private def mentionsFin (statement : Expr) : Bool :=
  (statement.find? fun e => e.isConstOf ``Fin || e.isConstOf ``Fin.val ||
    e.isConstOf ``Fin.mk || (match e with | .proj ``Fin _ _ => true | _ => false)).isSome

/-- A raw fiber value built from a quantified membership proof cannot be an
argument of the target first-order symbol. Keep that source's native form
unless the projector, equality, predicate or operation bridges remove it. -/
private def hasEscapingFiber (statement : Expr) : Bool :=
  (statement.find? fun e =>
    (e.isAppOfArity ``Fin.mk 3 || e.isAppOfArity ``decode 5) && e.appArg!.hasLooseBVars).isSome

private def finiteNumeric (term : Expr) : Bool :=
  term.getAppFn.constName?.any fun name =>
    [``Fin.mk, ``Fin.ofNat, ``OfNat.ofNat, `Nat.cast, `NatCast.natCast,
      ``CoeTC.coe, ``CoeT.coe, ``CoeOut.coe].contains name

private def projectedValue? (expr : Expr) : Option Expr :=
  match expr with
  | .proj ``Fin 0 x => some x
  | .app _ x => if expr.isAppOf ``Fin.val || finiteNumeric expr then some x else none
  | _ => none

/-- Reduce the actual projection of an observed numeral, cast or constructor.
Checking definitional equality with `Fin.val` preserves nonstandard coercions. -/
private def finiteProjection? (expr : Expr) : MetaM (Option Expr) := do
  let some value := projectedValue? expr | return none
  unless finiteNumeric value do return none
  let type ← inferType value
  unless type.isAppOfArity ``Fin 1 do return none
  let projection := mkApp2 (mkConst ``Fin.val) type.appArg! value
  unless ← withoutModifyingState (isDefEq expr projection) do return none
  let reduced ← whnfD value
  unless reduced.isAppOfArity ``Fin.mk 3 do return none
  return some reduced.appFn!.appArg!

/-- After rebuilding the finite binder, both sides of an equivalence may
differ only in proof arguments. Use one spelling when Lean checks that the
sides are definitionally equal, before screening for residual fiber values. -/
private def canonicalFiniteIff (statement : Expr) : MetaM Expr := do
  let .app (.const ``Not _) body := statement.consumeMData | return statement
  let some (left, right) := body.iff? | return statement
  unless left != right && (← withoutModifyingState (isDefEq left right)) do return statement
  return mkNot (mkIff left left)

private def simplify (source : Source) (context : Simp.Context) (locals : Array FVarId)
    (finite normalizeFinite : Bool) : MetaM Source := do
  let some proof := source.proof? | return source
  let saved ← saveState
  tryCatchRuntimeEx (withMaxHeartbeats 8000 do
    let defaults := Simp.mkDefaultMethodsCore {}
    let methods := { defaults with pre := fun e => do
      if normalizeFinite then
        if let some value ← finiteProjection? e then
          let equality ← mkEq e value
          let proof ← mkExpectedTypeHint (← mkEqRefl value) equality
          return .visit { expr := value, proof? := some proof }
      let some proof ← rewrite? locals finite e | return ← defaults.pre e
      let some (_, _, rhs) := (← inferType proof).eq? | return ← defaults.pre e
      return .visit { expr := rhs, proof? := some proof } }
    let (result, _) ← Simp.main source.statement context (methods := methods)
    let statement ← instantiateMVars result.expr
    let statement ← if finite && source.role == .negatedConjecture && statement != source.statement then
      canonicalFiniteIff statement
    else pure statement
    if statement == source.statement || statement.hasMVar || hasEscapingFiber statement then
      saved.restore
      return source
    let proof ← match result.proof? with
      | some equality => mkEqMP equality proof
      | none => pure proof
    let proof ← mkExpectedTypeHint proof statement
    trace[vampire] "guarded carriers: {source.name}: {statement}"
    return { source with statement, proof? := some proof }) fun error => do
      if error.isInterrupt then throw error
      trace[vampire] "guarded carriers: {source.name}: {error.toMessageData}"
      saved.restore
      return source

/-- Expose just the constructor and function results used by the rewritten
statements. The proof of membership keeps the same term and index as the
guard, so replay can use the generated fact directly. -/
private def closures (sources : Array Source) (finiteLocals : Bool) : MetaM (Array Source) := do
  let original ← getLCtx
  let facts ← IO.mkRef (#[] : Array Source)
  let add (proof : Expr) : MetaM Unit := do
    let locals := (← getLCtx).getFVars.filter fun x => !original.contains x.fvarId!
    let proof ← mkLambdaFVars locals proof (usedOnly := true)
    let statement := (← inferType proof).headBeta
    let prior ← facts.get
    if !statement.hasMVar && !(prior.any (fun fact => fact.statement == statement)) then
      let fact : Source := {
        name := Name.mkSimple s!"carrier_closure_{prior.size}"
        statement := statement
        proof? := some proof
      }
      facts.set (prior.push fact)
  if finiteLocals then
    for decl in original do
      if decl.type.isAppOfArity ``Fin 1 then
        add (mkApp2 (mkConst ``Fin.isLt) decl.type.appArg! (mkFVar decl.fvarId))
  for source in sources do
    let fin := finiteLocals && mentionsFin source.statement
    unless fin || (source.statement.find? fun e => e.isConstOf ``pack || e.isConstOf ``map).isSome do
      continue
    let saved ← saveState
    let prior ← facts.get
    tryCatchRuntimeEx (withMaxHeartbeats 4000 do
      let _ ← Meta.transform source.statement (pre := fun e => do
        if e.isAppOfArity ``pack 4 then
          let args := e.getAppArgs
          unless args[3]!.isAppOf ``decode do
            add (mkAppN (mkConst ``valid_pack e.getAppFn.constLevels!) args)
        if e.isAppOfArity ``map 8 then
          add (mkAppN (mkConst ``map_valid e.getAppFn.constLevels!) e.getAppArgs)
        if fin then
          let term? := match e with
            | .proj ``Fin 0 x => some x
            | .fvar _ => some e
            | _ =>
              if e.isAppOfArity ``Fin.val 2 then some e.appArg! else none
          if let some term := term? then
            let type ← inferType term
            if type.isAppOfArity ``Fin 1 then
              add (mkApp2 (mkConst ``Fin.isLt) type.appArg! term)
        return .continue e)
      pure ()) fun error => do
        if error.isInterrupt then throw error
        saved.restore
        facts.set prior
  facts.get

/-- Local families with dependent functions use the section representation in
`Fibers`. Keep their binders and applications available for the same packing
pass. Families bound only inside a premise stay available for grounding. -/
private def localCarrierFamilies (sources : Array Source) : MetaM (Array FVarId) := do
  let mut families := #[]
  let mut sections := #[]
  for decl in ← getLCtx do
    let type := decl.type
    unless type.isForall do continue
    let (isFamily, section?) ← forallTelescope type fun xs result => do
      let isFamily := xs.size == 1 && (match result with | .sort level => !level.isZero | _ => false)
      let section? := match result with
        | .app (.fvar id) index => if xs.contains index then some id else none
        | _ => none
      return (isFamily, section?)
    if isFamily then families := families.push decl.fvarId
    if let some id := section? then sections := sections.push id
  let isPacked (id : FVarId) (statement : Expr) :=
    (statement.find? fun e =>
      (e.isAppOfArity ``Sigma 2 || e.isAppOfArity ``PSigma 2) && e.appArg!.eta == mkFVar id).isSome
  let context ← getLCtx
  return families.filter fun id =>
    !sections.contains id &&
      !context.getFVars.any (fun x => (context.find? x.fvarId!).any (isPacked id ∘ (·.type))) &&
      !sources.any (isPacked id ∘ (·.statement)) &&
      sources.any (fun source =>
        (source.statement.find? fun e =>
          (binder? e).any fun (domain, _, _) => domain.isApp && domain.getAppFn == mkFVar id).isSome)

private def tinyFin (statement : Expr) : Bool :=
  (statement.find? fun e =>
    (binder? e).any fun (domain, _, _) =>
      if !domain.isAppOfArity ``Fin 1 then false else
      let index := domain.appArg!
      let numeral := if index.isAppOfArity ``OfNat.ofNat 3 then index.appFn!.appArg! else index
      (match numeral with | .lit (.natVal n) => n ≤ 1 | _ => false) || numeral.isConstOf ``Nat.zero ||
        (numeral.isAppOfArity ``Nat.succ 1 && numeral.appArg!.isConstOf ``Nat.zero)).isSome

/-- Use guards when the negated goal actually quantifies over Fin, or when
a tiny fiber appears in a premise. Introduced fixed-index arguments already
have a representable native sort and share that sort with their premises. -/
private def needsFiniteGuards (sources : Array Source) : Bool :=
  if !(sources.any (·.role == .negatedConjecture)) then true else
  sources.any fun source =>
    tinyFin source.statement || (source.role == .negatedConjecture &&
      (source.statement.find? fun e =>
        (binder? e).any fun (domain, _, _) => domain.isAppOfArity ``Fin 1).isSome)

private def constructorEquality (source : Source) : Bool :=
  source.role == .negatedConjecture &&
    (source.statement.find? fun e =>
      if !e.isAppOfArity ``Eq 3 then false else
      let arguments := e.getAppArgs
      (arguments[0]!.isAppOfArity ``Fin 1 && finiteNumeric arguments[1]! &&
        finiteNumeric arguments[2]!) ||
      (arguments[0]!.isConstOf ``Nat &&
        ((projectedValue? arguments[1]!).any finiteNumeric ||
          (projectedValue? arguments[2]!).any finiteNumeric))).isSome

/-- A directly requested bound on an introduced Fin term is itself a
proof-producing source. Ordinary comparisons keep their native symbols. -/
private def nativeBound (sources : Array Source) : MetaM (Array Source) := do
  let some source := sources.find? (·.role == .negatedConjecture) | return #[]
  unless source.statement.isAppOfArity ``Not 1 do return #[]
  let target := source.statement.appArg!
  unless target.isAppOf ``LT.lt || target.isAppOf ``Nat.lt do return #[]
  for decl in ← getLCtx do
    if decl.type.isAppOfArity ``Fin 1 then
      let proof := mkApp2 (mkConst ``Fin.isLt) decl.type.appArg! (mkFVar decl.fvarId)
      let statement ← inferType proof
      if ← isDefEq statement target then
        return #[{ name := `carrier_native_bound, statement, proof? := some proof }]
  return #[]

/-- Rewrites binders using checked equivalences and stores the transported
proof as the source for replay. -/
def encode (sources : Array Source) : MetaM (Array Source) := do
  let env ← getEnv
  let relevantLocals ← (← getLCtx).getFVars.filterM fun x => do
    let type ← inferType x
    return canMentionFamily env type || mentionsFamily env type
  let relevant (source : Source) :=
    mentionsFamily env source.statement || mentionsFin source.statement ||
      source.statement.hasAnyFVar (fun id => relevantLocals.contains (mkFVar id))
  let finite := needsFiniteGuards sources
  let bound ← if finite then pure #[] else nativeBound sources
  unless sources.any relevant do return sources ++ bound
  let mut theorems : SimpTheorems := {}
  for lemma in [``exists_prop, ``pack_decode] do
    theorems ← theorems.addConst lemma
  let config : Simp.Config := { maxSteps := 1024, proj := true }
  let congr ← getSimpCongrTheorems
  let context ← Simp.mkContext config #[theorems] congr
  let constructors := sources.any constructorEquality
  let finiteContext ← if finite || constructors then do
      for lemma in [``Fin.ext_iff, ``Fin.lt_def, ``Fin.le_def, ``Fin.val_mk, ``Fin.val_ofNat,
          ``fin_literal_val, ``Nat.zero_mod, ``fin_zero_bound, ``fin_one_bound] do
        theorems ← theorems.addConst lemma
      Simp.mkContext config #[theorems] congr
    else pure context
  let locals ← localCarrierFamilies sources
  let sources ← sources.mapM fun source =>
    if relevant source then
      let normalizeFinite := finite || constructorEquality source
      let context := if normalizeFinite then finiteContext else context
      simplify source context locals finite normalizeFinite
    else pure source
  return sources ++ bound ++ (← closures sources finite)

/-- Align observed fixed-index comparisons that can reify as opaque
applications, including comparisons of two goal-local values. The left side
retains the original application, and Lean checks that it is the standard
Fin comparison before linking it to the natural-number order. -/
def comparisonBridges (sources : Array Source) : MetaM (Array Source) := do
  let facts ← IO.mkRef (#[] : Array Source)
  let original ← getLCtx
  for source in sources do
    if (← facts.get).size ≥ 16 then break
    unless mentionsFin source.statement do continue
    let saved ← saveState
    let prior ← facts.get
    tryCatchRuntimeEx (withMaxHeartbeats 2000 do
      let _ ← Meta.transform source.statement (pre := fun expr => do
        let lemma? := if expr.isAppOfArity ``LT.lt 4 then some ``Fin.lt_def
          else if expr.isAppOfArity ``LE.le 4 then some ``Fin.le_def else none
        if let some lemma := lemma? then
          let args := expr.getAppArgs
          let ambient (e : Expr) := e.isFVar && original.contains e.fvarId!
          if args[0]!.isAppOfArity ``Fin 1 && (args[2]!.isApp || args[3]!.isApp ||
              (ambient args[2]! && ambient args[3]!)) then
            let proof := mkApp3 (mkConst lemma) args[0]!.appArg! args[2]! args[3]!
            if let some (left, right) := (← inferType proof).iff? then
              if ← withoutModifyingState (isDefEq left expr) then
                let proposition := mkApp2 (mkConst ``Iff) expr right
                let proof ← mkExpectedTypeHint proof proposition
                let locals := (← getLCtx).getFVars.filter fun x => !original.contains x.fvarId!
                let proof ← mkLambdaFVars locals proof (usedOnly := true)
                let statement ← inferType proof
                let current ← facts.get
                if current.size < 16 && !statement.hasMVar &&
                    !(current.any (fun fact => fact.statement == statement)) then
                  facts.set (current.push {
                    name := Name.mkSimple s!"carrier_order_{current.size}"
                    statement
                    proof? := some proof
                  })
        return .continue expr)
      pure ()) fun error => do
        if error.isInterrupt then throw error
        saved.restore
        facts.set prior
  return sources ++ (← facts.get)

end VampireHammer.IR.GuardedCarriers
