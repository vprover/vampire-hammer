import VampireHammer.IR.Check
import VampireHammer.IR.Interpret
import Std.Data.HashMap

/-!
# First-order encoding of higher-order problems

A ground problem that only a higher-order dialect can express is translated
into an equivalent problem that TF0 can express, so that Vampire's first-order
calculus can search it too. The translation is applicative, and every new
symbol keeps a Lean meaning:

* a function type `σ → τ` used as data becomes the sort `Arrow(σ, τ)`, a type
  constructor interpreted as `fun α β => α → β`, and a predicate type
  `σ → Prop` the sort `Pred(σ)`, interpreted as `fun α => α → Prop` (TF1
  type arguments cannot be `$o`);
* application of a function-valued term is the polymorphic constant
  `app : Arrow(T0, T1) → T0 → T1`, interpreted as `fun f x => f x`, or
  `appP : Pred(T0) → T0 → $o` for a predicate;
* a partially applied constant `c a₁ … aₖ` becomes `c_k a₁ … aₖ`, where `c_k`
  is interpreted as `c` itself, with the axiom
  `app(…app(c_k x₁ … xₖ, xₖ₊₁)…, xₙ) = c x₁ … xₙ`;
* a λ-abstraction is lifted to a constant over its free variables,
  interpreted as the corresponding closed Lean λ, with the axiom
  `app(lam y₁ … yₘ, x) = body`;
* `Arrow` and `Pred` get extensionality axioms
  `(∀ x, app f x = app g x) → f = g`.

The interpretation of an encoded fact is definitionally equal to its source
statement (by β-reduction), so source proofs still apply; the new axioms are
proved by `rfl` and `funext`. Replay therefore needs nothing special.

A ground problem is encoded into TF0: partial-application constants are
ground instances, and extensionality is stated per `Arrow`/`Pred` instance.
A polymorphic problem is encoded into TF1: a lifted λ takes the type
parameters of its fact, a partial-application constant those of its
constant (with the same Lean meaning), and extensionality is one polymorphic
axiom each.
-/

namespace VampireHammer.IR.Encoding

open Lean Meta

private structure State where
  sig : Signature
  arrow : Nat
  pred : Nat
  app : Nat
  appP : Nat
  /-- Ground problem: ground new constants and extensionality instances. -/
  ground : Bool
  partials : Std.HashMap (Nat × List Ty × Nat) Nat := {}
  lambdas : Std.HashMap (Tm × Array Expr × Nat) Nat := {}
  /-- Defining axioms of the new constants: name, type parameters, body. -/
  definitions : Array (Name × Array (Name × Expr) × Tm) := #[]

private abbrev EncM := StateRefT State MetaM

/-- `fun (α : Sort u) (β : Sort v) => α → β`. -/
private def arrowInterp : Interp :=
  let u := Level.param `u
  let v := Level.param `v
  { levelParams := [`u, `v]
    value := .lam `α (.sort u) (.lam `β (.sort v) (.forallE `a (.bvar 1) (.bvar 1) .default) .default)
      .default }

/-- `fun (α : Sort u) => α → Prop`. -/
private def predInterp : Interp :=
  let u := Level.param `u
  { levelParams := [`u]
    value := .lam `α (.sort u) (.forallE `a (.bvar 0) (.sort .zero) .default) .default }

/-- `fun (α : Sort u) (β : Sort v) (f : α → β) (x : α) => f x`. -/
private def appInterp : Interp :=
  let u := Level.param `u
  let v := Level.param `v
  { levelParams := [`u, `v]
    value := .lam `α (.sort u) (.lam `β (.sort v)
      (.lam `f (.forallE `a (.bvar 1) (.bvar 1) .default)
        (.lam `x (.bvar 2) (.app (.bvar 1) (.bvar 0)) .default) .default) .default) .default }

/-- `fun (α : Sort u) (p : α → Prop) (x : α) => p x`. -/
private def appPInterp : Interp :=
  let u := Level.param `u
  { levelParams := [`u]
    value := .lam `α (.sort u)
      (.lam `p (.forallE `a (.bvar 0) (.sort .zero) .default)
        (.lam `x (.bvar 1) (.app (.bvar 1) (.bvar 0)) .default) .default) .default }

/-- The encoding of a type used as data: predicate types become `Pred`, other
function types `Arrow`. -/
private def encTy (arrow pred : Nat) : Ty → Ty
  | .arrow d .prop => .con pred [encTy arrow pred d]
  | .arrow d c => .con arrow [encTy arrow pred d, encTy arrow pred c]
  | .con c args => .con c (args.map (encTy arrow pred))
  | t => t

private def enc (t : Ty) : EncM Ty := do
  let s ← get
  return encTy s.arrow s.pred t

/-- The encoded declared type of a constant: its own arguments stay
first-order arguments; argument and result types are encoded. -/
private def encDeclType (arrow pred : Nat) (type : Ty) : Ty :=
  let (domains, result) := type.unArrows
  Ty.arrows (domains.map (encTy arrow pred)) (encTy arrow pred result)

private def inferOrig (sig : Signature) (tyParams : Nat) (bound : List Ty) (t : Tm) : EncM Ty :=
  match sig.inferTm tyParams bound t with
  | .ok ty => pure ty
  | .error e => throwError "IR encoding: {e}"

private def newConst (decl : ConstDecl) : EncM Nat :=
  modifyGet fun s => (s.sig.consts.size, { s with sig := { s.sig with consts := s.sig.consts.push decl } })

/-- Apply `base`, of original type `ty`, to encoded arguments with `app`
(or `appP` for a predicate). -/
private def applyAll (base : Tm) (ty : Ty) (args : Array Tm) : EncM Tm := do
  let s ← get
  let mut base := base
  let mut ty := ty
  for arg in args do
    match ty with
    | .arrow d .prop =>
      base := Tm.mkAppN (.const s.appP [← enc d]) #[base, arg]
      ty := .prop
    | .arrow d c =>
      base := Tm.mkAppN (.const s.app [← enc d, ← enc c]) #[base, arg]
      ty := c
    | _ => throwError "IR encoding: application of a non-function"
  return base

/-- Rename the loose bound variables of `t` (seen at binder depth `depth`)
that are in `free` (outer indices, outermost first) to the binders of the
lifted constant, and keep bound ones. -/
private def renameFree (free : Array Nat) (t : Tm) (depth : Nat := 0) : Tm :=
  match t with
  | .bvar i =>
    if i < depth then .bvar i
    else match free.findIdx? (· == i - depth) with
      | some p => .bvar (depth + (free.size - 1 - p))
      | none => .bvar i
  | .app f a => .app (renameFree free f depth) (renameFree free a depth)
  | .lam ty b => .lam ty (renameFree free b (depth + 1))
  | t => t

/-- Loose bound variable indices of a term, relative to its own scope. -/
private def looseIndices (t : Tm) (depth : Nat := 0) : List Nat :=
  match t with
  | .bvar i => if i ≥ depth then [i - depth] else []
  | .app f a => looseIndices f depth ++ looseIndices a depth
  | .lam _ b => looseIndices b (depth + 1)
  | _ => []

/-- The first `m` domains of a type and the remaining type. -/
private def splitArrows : Nat → Ty → List Ty × Ty
  | 0, t => ([], t)
  | n + 1, .arrow d c => let (ds, r) := splitArrows n c; (d :: ds, r)
  | _, t => ([], t)

/-- The first-order arity of a constant in the encoding: that of its type
schema (`encDeclType`). An instance can have more arrows, as `Prod.fst` at
`T0 := ℕ → ℕ`; the extra arguments are applied with `app`. -/
private def schemaArity (orig : Signature) (c : Nat) : Nat :=
  (orig.consts[c]?.map (·.type.unArrows.1.length)).getD 0

/-- Use a global constant's actual type binders for its partial application
law. In particular two type parameters may share a universe. Rename only
the levels which interpretation infers from these binders, keeping them
distinct from the declaration's fixed universe parameters. -/
private def partialTypeParams (interp : Interp) (n : Nat) : MetaM (Array (Name × Expr)) := do
  let fallback := (Array.range n).map fun i => (Name.mkSimple s!"T{i}", mkSort Level.one)
  if n == 0 || !interp.value.isConst || interp.levelParams.isEmpty then return fallback
  let levels ← interp.levelParams.mapM fun _ => do return Level.param (← mkFreshId)
  let mut type := (← inferType interp.value).instantiateLevelParams interp.levelParams levels
  let mut params := #[]
  for i in [:n] do
    let .forallE _ domain body _ := type.consumeMData | return fallback
    unless domain.isSort do return fallback
    params := params.push (Name.mkSimple s!"T{i}", domain)
    type := body
  return params

/-- `∀ x̄ : ds, body`, outermost binder `ds[0]`. -/
private def foralls (ds : List Ty) (body : Tm) : EncM Tm := do
  let mut body := body
  for d in ds.reverse do
    let d ← enc d
    body := .app (.builtin .all [d]) (.lam d body)
  return body

/-- Run `k` with local types for type parameters. -/
private def withTypeLocals (params : Array (Name × Expr)) (k : Array Expr → MetaM α) : MetaM α :=
  go 0 #[]
where
  go (i : Nat) (acc : Array Expr) : MetaM α := do
    if h : i < params.size then
      withLocalDeclD params[i].1 params[i].2 fun x => go (i + 1) (acc.push x)
    else k acc
  termination_by params.size - i

mutual

/-- Encode a term of a fact with type parameters `tyParams`, whose bound
variables have the original types `bound` (innermost first). -/
private partial def encTm (orig : Signature) (tyParams : Array (Name × Expr)) (bound : List Ty)
    (t : Tm) : EncM Tm := do
  let (head, args) := t.getAppFnArgs
  let k := tyParams.size
  match head with
  | .builtin b tys =>
    match b, tys, args.toList with
    | .all, [ty], [.lam _ body] | .ex, [ty], [.lam _ body] =>
      let ty' ← enc ty
      return .app (.builtin b [ty']) (.lam ty' (← encTm orig tyParams (ty :: bound) body))
    | _, _, _ =>
      let encoded ← args.mapM (encTm orig tyParams bound)
      let n := min b.arity args.size
      let base := Tm.mkAppN (.builtin b (← tys.mapM enc)) (encoded.extract 0 n)
      if n == args.size then return base
      let (_, baseTy) := splitArrows n (b.type.subst tys.toArray)
      applyAll base baseTy (encoded.extract n encoded.size)
  | .const c tys =>
    let some decl := orig.consts[c]? | throwError "IR encoding: unknown constant {c}"
    let m := schemaArity orig c
    let (_, result) := splitArrows m (decl.type.subst tys.toArray)
    let encoded ← args.mapM (encTm orig tyParams bound)
    if args.size ≥ m then
      let base := Tm.mkAppN (.const c (← tys.mapM enc)) (encoded.extract 0 m)
      applyAll base result (encoded.extract m encoded.size)
    else
      let head ← partialConst orig c tys args.size
      return Tm.mkAppN head encoded
  | .bvar i =>
    let some ty := bound[i]? | throwError "IR encoding: loose bound variable {i}"
    applyAll (.bvar i) ty (← args.mapM (encTm orig tyParams bound))
  | .lam ty body =>
    let lifted ← liftLambda orig tyParams bound ty body
    let lamTy ← inferOrig orig k bound head
    applyAll lifted lamTy (← args.mapM (encTm orig tyParams bound))
  | .app .. => throwError "IR encoding: unexpected application head"

/-- The constant for `c` at type arguments `tys` applied to its first `n`
arguments only, as a head term. Ground problems get a ground constant per
instance; polymorphic ones one constant with `c`'s type parameters and
meaning. -/
private partial def partialConst (orig : Signature) (c : Nat) (tys : List Ty) (n : Nat) :
    EncM Tm := do
  let s ← get
  let decl := orig.consts[c]!
  let m := schemaArity orig c
  let key := if s.ground then (c, tys, n) else (c, [], n)
  let encTys ← tys.mapM enc
  let headOf (p : Nat) : Tm := if s.ground then .const p [] else .const p encTys
  if let some p := s.partials[key]? then return headOf p
  -- The constant's own type schema (ground: its instance at `tys`).
  let (k, type) := if s.ground then (0, decl.type.subst tys.toArray) else (decl.tyParams, decl.type)
  let (domains, result) := splitArrows m type
  let rest := Ty.arrows (domains.drop n) result
  let interp ← if s.ground then
      pure { value := ← Interpret.interpTm orig.resolver #[] #[] (.const c tys) }
    else match decl.interp with
      | some interp => pure interp
      | none => throwError "IR encoding: prover symbol {decl.name} has no meaning"
  let p ← newConst { name := s!"{decl.name}_{n}", tyParams := k
                     type := Ty.arrows (← (domains.take n).mapM enc) (← enc rest)
                     interp := some interp }
  modify fun s => { s with partials := s.partials.insert key p }
  -- ∀ x₁ … xₘ, app(…app(p x₁ … xₙ, xₙ₊₁)…, xₘ) = c x₁ … xₘ
  let params := (List.range k).map Ty.var
  let selfTys ← if s.ground then tys.mapM enc else pure params
  let vars := (List.range m).reverse.toArray.map Tm.bvar
  let lhs ← applyAll (Tm.mkAppN (.const p (if s.ground then [] else params)) (vars.extract 0 n))
    rest (vars.extract n m)
  let rhs := Tm.mkAppN (.const c selfTys) vars
  let body ← foralls domains (Tm.mkAppN (.builtin .eq [← enc result]) #[lhs, rhs])
  let definition := (Name.mkSimple s!"{decl.name}_{n}_def", ← partialTypeParams interp k, body)
  modify fun s => { s with definitions := s.definitions.push definition }
  return headOf p

/-- Lift `λ (x : ty), body` (in a scope with original types `bound`, in a fact
with type parameters `tyParams`) to a constant over the fact's type
parameters and its free variables, applied to them. -/
private partial def liftLambda (orig : Signature) (tyParams : Array (Name × Expr)) (bound : List Ty)
    (ty : Ty) (body : Tm) : EncM Tm := do
  let k := tyParams.size
  let lam := Tm.lam ty body
  let free := (looseIndices lam).eraseDups.toArray.qsort (· > ·)
  let freeTys ← free.mapM fun i => match bound[i]? with
    | some t => pure t
    | none => throwError "IR encoding: loose bound variable {i}"
  -- The closed term `λ y₁ … yₘ x, body`, outermost binder first.
  let closed := freeTys.foldr (fun t acc => Tm.lam t acc) (renameFree free lam)
  let bodyTy ← inferOrig orig k (ty :: bound) body
  let params := (List.range k).map Ty.var
  -- Closing an inner lambda over its captures can reproduce the enclosing
  -- lambda exactly. Only the captures are ordinary arguments of the lifted
  -- symbol. The remaining arrows use app or appP, so the split matters.
  -- The IR term also omits its Lean universe constraints. Reuse a symbol
  -- across binder renamings only when those parameter sorts agree.
  let key := (closed, tyParams.map (·.2), free.size)
  let id ← match (← get).lambdas[key]? with
    | some id => pure id
    | none =>
      -- `fun T̄ ȳ x => body`: the fact's type parameters first.
      let value ← withTypeLocals tyParams fun αs => do
        mkLambdaFVars αs (← Interpret.interpTm orig.resolver αs #[] closed)
      let levelParams := (collectLevelParams {} value).params.toList
      let index := (← get).lambdas.size
      let id ← newConst { name := s!"lam{index}", tyParams := k
                          type := Ty.arrows (← freeTys.toList.mapM enc) (← enc (.arrow ty bodyTy))
                          interp := some { levelParams, value } }
      modify fun s => { s with lambdas := s.lambdas.insert key id }
      -- ∀ y₁ … yₘ x, app(lam T̄ y₁ … yₘ, x) = body
      let scope := ty :: freeTys.toList.reverse
      let renamedBody := match renameFree free lam with
        | .lam _ b => b
        | t => t
      let encodedBody ← encTm orig tyParams scope renamedBody
      let m := free.size
      let ys := (List.range m).reverse.toArray.map fun i => Tm.bvar (i + 1)
      let lhs ← applyAll (Tm.mkAppN (.const id params) ys) (.arrow ty bodyTy) #[.bvar 0]
      let equation := Tm.mkAppN (.builtin .eq [← enc bodyTy]) #[lhs, encodedBody]
      let body ← foralls scope.reverse equation
      let definition := (Name.mkSimple s!"lam{index}_def", tyParams, body)
      modify fun s => { s with definitions := s.definitions.push definition }
      pure id
  return Tm.mkAppN (.const id params) (free.map Tm.bvar)

end

/-- The `Arrow` and `Pred` instances occurring in a type. -/
private partial def functionSorts (arrow pred : Nat) : Ty → Array Ty
  | t@(.con c args) =>
    let inner := args.foldl (fun acc a => acc ++ functionSorts arrow pred a) #[]
    if c == arrow || c == pred then inner.push t else inner
  | .arrow d c => functionSorts arrow pred d ++ functionSorts arrow pred c
  | _ => #[]

private partial def tmTypes : Tm → Array Ty
  | .const _ tys | .builtin _ tys => tys.toArray
  | .app f a => tmTypes f ++ tmTypes a
  | .lam ty b => #[ty] ++ tmTypes b
  | _ => #[]

/-- Prove `∀ x̄, l = r` where `l` and `r` are definitionally equal. -/
private def proveByRfl (statement : Expr) : MetaM Expr :=
  forallTelescope statement fun xs body => do
    let some (_, lhs, _) := body.eq? | throwError "IR encoding: not an equation: {body}"
    let proof ← mkExpectedTypeHint (← mkEqRefl lhs) body
    mkLambdaFVars xs proof

/-- Prove `∀ T̄ f g, (∀ x, app f x = app g x) → f = g` by `funext`. -/
private def proveExtensionality (statement : Expr) : MetaM Expr :=
  forallTelescope statement fun xs body => do
    unless xs.size ≥ 3 do throwError "IR encoding: unexpected extensionality statement"
    let (f, g, h) := (xs[xs.size - 3]!, xs[xs.size - 2]!, xs[xs.size - 1]!)
    let some (_, _, _) := body.eq? | throwError "IR encoding: not an equation: {body}"
    let funType ← whnf (← inferType f)
    let .forallE _ α β _ := funType | throwError "IR encoding: not a function sort {funType}"
    let u ← getLevel α
    let v ← getLevel β
    let family := Expr.lam `x α β .default
    let h' ← mkExpectedTypeHint h (← withLocalDeclD `x α fun x => do
      mkForallFVars #[x] (← mkEq (mkApp f x) (mkApp g x)))
    let proof := mkApp4 (mkConst ``funext [u, v]) α family f g |>.app h'
    mkLambdaFVars xs (← mkExpectedTypeHint proof body)

/-- `∀ f g : funTy, (∀ x : d, apply f x = apply g x) → f = g`, with equality
at `r` for the applications. -/
private def extensionalityBody (funTy d r : Ty) (apply : Tm → Tm → Tm) : Tm :=
  let pointwise := Tm.app (.builtin .all [d]) (.lam d
    (Tm.mkAppN (.builtin .eq [r]) #[apply (.bvar 2) (.bvar 0), apply (.bvar 1) (.bvar 0)]))
  Tm.app (.builtin .all [funTy]) (.lam funTy (Tm.app (.builtin .all [funTy]) (.lam funTy
    (Tm.mkAppN (.builtin .imp []) #[pointwise, Tm.mkAppN (.builtin .eq [funTy]) #[.bvar 1, .bvar 0]]))))

/-- The first-order encoding of a higher-order problem: TF0 for a ground
problem, TF1 for a polymorphic one. -/
def encode (p : Problem) : MetaM (Option Problem) := do
  let ground := p.facts.all (·.tyParams.isEmpty)
  let orig := p.sig
  let arrow := orig.tycons.size
  let pred := arrow + 1
  let app := orig.consts.size
  let appP := app + 1
  let sig : Signature := {
    groundInstances := orig.groundInstances
    tycons := orig.tycons ++ #[{ name := "Arrow", arity := 2, interp := arrowInterp },
                               { name := "Pred", arity := 1, interp := predInterp }]
    consts := (orig.consts.map fun d => { d with type := encDeclType arrow pred d.type }) ++
      #[{ name := "app", tyParams := 2
          type := .arrow (.con arrow [.var 0, .var 1]) (.arrow (.var 0) (.var 1))
          interp := some appInterp },
        { name := "appP", tyParams := 1
          type := .arrow (.con pred [.var 0]) (.arrow (.var 0) .prop)
          interp := some appPInterp }] }
  let run : EncM (Array Fact) := p.facts.mapM fun fact => do
    return { fact with body := ← encTm orig fact.tyParams [] fact.body }
  let (facts, s) ← run.run { sig, arrow, pred, app, appP, ground }
  let sig := s.sig
  -- Defining axioms of partial applications and lifted λs.
  let mut extra := #[]
  for (name, tyParams, body) in s.definitions do
    let fact : Fact := { name := name, role := .axiom, tyParams := tyParams, body := body,
                         statement := default }
    let statement ← sig.interpFact fact
    extra := extra.push { fact with statement, proof? := some (← proveByRfl statement) }
  -- Extensionality: per ground instance, or one polymorphic axiom each.
  -- Not from `app`/`appP` themselves: their types always mention both sorts.
  let types := ((sig.consts.zipIdx.filter fun (_, i) => i != app && i != appP).map (·.1.type)) ++
    (facts ++ extra).foldl (fun acc f => acc ++ tmTypes f.body) #[]
  let mut sorts : Array Ty := #[]
  for ty in types do
    for t in functionSorts arrow pred ty do
      unless sorts.contains t do sorts := sorts.push t
  let mut instances : Array (Array (Name × Expr) × Ty) := #[]
  if ground then
    instances := sorts.filterMap fun t => if t.hasVar then none else some (#[], t)
  else
    let headed (c : Nat) : Ty → Bool
      | .con c' _ => c' == c
      | _ => false
    -- Each argument of funext has its own universe. The encodings of
    -- Arrow and Pred support the same generality. Fixing these binders to
    -- Type would drop the law when grounding at a type in Type u.
    let extParams (n : Nat) : MetaM (Array (Name × Expr)) :=
      (Array.range n).mapM fun i => do
        return (Name.mkSimple s!"T{i}", mkSort (.param (← mkFreshId)))
    if sorts.any (headed arrow) then
      instances := instances.push (← extParams 2, .con arrow [.var 0, .var 1])
    if sorts.any (headed pred) then
      instances := instances.push (← extParams 1, .con pred [.var 0])
  for (tyParams, funTy) in instances do
    let body := match funTy with
      | .con _ [d, r] => extensionalityBody funTy d r fun f x => Tm.mkAppN (.const app [d, r]) #[f, x]
      | .con _ [d] => extensionalityBody funTy d .prop fun f x => Tm.mkAppN (.const appP [d]) #[f, x]
      | _ => default
    let fact : Fact := { name := `function_ext, role := .axiom, tyParams := tyParams, body := body,
                         statement := default }
    let statement ← sig.interpFact fact
    extra := extra.push { fact with statement, proof? := some (← proveExtensionality statement) }
  let problem := { sig, facts := facts ++ extra }
  if let .error e := problem.check then
    throwError "IR encoding produced an ill-typed problem: {e}"
  return some problem

namespace PropSort

/- TF1 permits $o as a formula argument. Type parameters need individual sorts.
Specializing a result variable to Prop can also turn Arrow into Pred.
Use an ordinary sort for propositions in data positions, so encoding a
type commutes with substitution. Both changes of representation are the
identity in Lean. -/

private def dataTy (truth : Ty) : Ty → Ty
  | .prop => truth
  | .arrow d r => .arrow (dataTy truth d) (dataTy truth r)
  | .con id args => .con id (args.map (dataTy truth))
  | t => t

/-- Only logical builtins consume and produce formulas. All variables,
applications, and lambda bodies use the data representation. -/
private partial def lower (truth : Ty) (pack holds : Tm) (formula : Bool) (term : Tm) : Tm :=
  let ty := dataTy truth
  let data := lower truth pack holds false
  let prop := lower truth pack holds true
  let fromData (t : Tm) := if formula then Tm.app holds t else t
  let fromFormula (t : Tm) := if formula then t else Tm.app pack t
  let (head, args) := term.getAppFnArgs
  match head, args with
  | .builtin b@(.all) [d], #[.lam _ body]
  | .builtin b@(.ex) [d], #[.lam _ body] =>
    fromFormula (.app (.builtin b [ty d]) (.lam (ty d) (prop body)))
  | .builtin .eq [t], #[a, b] =>
    fromFormula (Tm.mkAppN (.builtin .eq [ty t]) #[data a, data b])
  | .builtin .ite [t], _ =>
    fromData (Tm.mkAppN (.builtin .ite [ty t]) (args.mapIdx fun i a =>
      if i == 0 then prop a else data a))
  | .builtin .., _ => fromFormula (Tm.mkAppN head (args.map prop))
  | .const c tys, _ => fromData (Tm.mkAppN (.const c (tys.map ty)) (args.map data))
  | .lam d body, _ => fromData (Tm.mkAppN (.lam (ty d) (data body)) (args.map data))
  | _, _ => fromData (Tm.mkAppN head (args.map data))

private def bridge (sig : Signature) (name : Name) (ty : Ty) (f g : Tm) : MetaM Fact := do
  let lhs := Tm.app g (.app f (.bvar 0))
  let body := Tm.app (.builtin .all [ty]) (.lam ty (Tm.mkAppN (.builtin .eq [ty]) #[lhs, .bvar 0]))
  let fact : Fact := { name, role := .axiom, body, statement := default }
  let statement ← sig.interpFact fact
  let proof ← proveByRfl statement
  Meta.check proof
  return { fact with statement, proof? := some proof }

private def prepare (p : Problem) : MetaM Problem := do
  let truth := Ty.con p.sig.tycons.size []
  let pack := Tm.const p.sig.consts.size []
  let holds := Tm.const (p.sig.consts.size + 1) []
  let identity : Interp := { value := .lam `p (mkSort .zero) (.bvar 0) .default }
  let sig : Signature := { p.sig with
    tycons := p.sig.tycons.push { name := "Truth", arity := 0, interp := { value := mkSort .zero } }
    consts := (p.sig.consts.map fun d => { d with type := dataTy truth d.type }) ++
      #[{ name := "pack", tyParams := 0, type := .arrow .prop truth, interp := some identity },
        { name := "holds", tyParams := 0, type := .arrow truth .prop, interp := some identity }] }
  let facts := p.facts.map fun f => { f with body := lower truth pack holds true f.body.etaBuiltins }
  return { p with sig, facts := facts ++ #[← bridge sig `holds_pack .prop pack holds,
    ← bridge sig `pack_holds truth holds pack] }

end PropSort

private def mentionsProp : Ty → Bool
  | .prop => true
  | .arrow d c => mentionsProp d || mentionsProp c
  | .con _ args => args.attach.any fun ⟨arg, _⟩ => mentionsProp arg
  | .var _ => false

/-- A bare predicate result is fine. Prop can also hide in the domain
of a higher-order declaration, without appearing in any type argument. -/
def usesPropData (p : Problem) : Bool :=
  (p.facts.any fun fact => (tmTypes fact.body).any mentionsProp) ||
    p.sig.consts.any fun decl =>
      let (domains, result) := decl.type.unArrows
      domains.any mentionsProp || (result != .prop && mentionsProp result)

/-- Fallback for problems whose polymorphic first-order encoding would
use Prop as an individual sort. Retain all original statements and proofs. -/
def encodeWithPropSort (p : Problem) : MetaM (Option Problem) := do
  let some encoded ← encode (← PropSort.prepare p) | return none
  -- Check the conversion against the original IR interpretation. This
  -- preserves the existing treatment of Decidable instances for ite.
  for original in p.facts, fact in encoded.facts do
    let unchanged ← withNewMCtxDepth do
      isDefEq (← encoded.sig.interpFact fact) (← p.sig.interpFact original)
    unless unchanged do
      throwError "IR encoding: proposition conversion changed {fact.name}"
  return some encoded

end VampireHammer.IR.Encoding
