import Lean
import VampireHammer.IR.Basic
import VampireHammer.IR.Instances
import VampireHammer.Options

/-!
# Datatypes

Vampire reasons about algebraic datatypes natively: distinctness and
injectivity of constructors, and structural induction (`--induction struct`).
A first-order rendering declares each datatype with a `datatype` unit, a
Vampire extension of TPTP (`IR/TPTP.lean`).

A Lean inductive type `T` is a datatype here if it is recursive (induction is
the point; enumerations and sums keep their ordinary encoding), has no indices, is neither
mutual, nested nor a structure or class, its parameters are types, and every
constructor field is independent first-order data: no proofs, types,
functions, or fields that another field's type depends on. Some constructor
must be non-recursive, since Vampire rejects empty datatypes.

Vampire's datatype inferences are justified by the type's **laws**, facts of
role `.law` that are not rendered but bound during replay:

* **induction**: the recursor at a `Prop` motive,
  `∀ ps (motive : T ps → Prop), minor₁ → … → ∀ t, motive t`, proved by `T.rec`;
* **distinctness**: `∀ ps x̄ ȳ, ¬ cᵢ x̄ = cⱼ ȳ` for `i < j`, by `noConfusion`;
* **injectivity**: the generated `cᵢ.inj`.

Natural numbers are written with literals and `+ 1`, so for `Nat` the
facts `0 = Nat.zero` and `∀ n, n + 1 = Nat.succ n` (role `.bridge`, rendered
only with a datatype declaration) connect them to the constructors.
-/

namespace VampireHammer.IR.Datatypes

open Lean Meta

/-- The inductive type `name`, if it is a datatype (see the module comment). -/
def datatype? (name : Name) : MetaM (Option InductiveVal) := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? name | return none
  unless info.isRec && info.numIndices == 0 && info.all == [name] && info.numNested == 0 &&
      !info.isUnsafe do
    return none
  if isStructure env name || isClass env name then return none
  unless 0 < info.ctors.length && info.ctors.length ≤ 8 do return none
  let levels := info.levelParams.map Level.param
  forallTelescopeReducing info.type fun params result => do
    unless params.size == info.numParams do return none
    -- Parameters and the type itself live in `Type _`.
    let .sort (.succ _) := result | return none
    for p in params do
      let .sort (.succ _) ← whnfD (← inferType p) | return none
    let self := mkAppN (mkConst name levels) params
    let mut baseCase := false
    for ctor in info.ctors do
      let some (.ctorInfo c) := env.find? ctor | return none
      unless c.numFields ≤ 6 do return none
      let ctorType ← instantiateForall (← instantiateTypeLevelParams c.toConstantVal levels) params
      let ok ← forallTelescopeReducing ctorType fun fields _ => do
        unless fields.size == c.numFields do return none
        let mut recursive := false
        for field in fields do
          let type ← inferType field
          if (← isProp type) || (← isType field) then return none
          if type.hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then return none
          if (← whnfR type).isForall then return none
          if type.find? (·.isConstOf name) |>.isSome then
            unless ← isDefEq type self do return none
            recursive := true
        return some recursive
      let some recursive := ok | return none
      baseCase := baseCase || !recursive
    return if baseCase then some info else none

/-- The recursor of `T` at a `Prop` motive. -/
private def inductionLaw (info : InductiveVal) : MetaM (Option Source) := do
  let recName := mkRecName info.name
  let some (.recInfo recInfo) := (← getEnv).find? recName | return none
  let levels := info.levelParams.map Level.param
  let recLevels := if recInfo.levelParams.length == levels.length + 1 then .zero :: levels else levels
  let proof := mkConst recName recLevels
  let statement ← inferType proof
  -- The motive must be `Prop`-valued (no elimination-only-into-`Prop` surprises).
  let motiveOk ← forallBoundedTelescope statement (some (info.numParams + 1)) fun xs _ => do
    let some motive := xs[info.numParams]? | return false
    forallTelescopeReducing (← inferType motive) fun _ body => return body.isProp
  unless motiveOk do return none
  return some { name := .str info.name "induction_law", role := .law, statement, proof? := some proof }

/-- The distinctness laws of the constructor pairs of `T`. -/
private def distinctnessLaws (info : InductiveVal) : MetaM (Array Source) := do
  let levels := info.levelParams.map Level.param
  let ctors := info.ctors.toArray
  let mut result := #[]
  for hi : i in [:ctors.size] do
    for hj : j in [i + 1:ctors.size] do
      let law ← forallTelescopeReducing info.type fun params _ => do
        let applied (c : Name) := mkAppN (mkConst c levels) params
        forallTelescopeReducing (← inferType (applied ctors[i])) fun xs _ => do
          forallTelescopeReducing (← inferType (applied ctors[j])) fun ys _ => do
            let lhs := mkAppN (applied ctors[i]) xs
            let rhs := mkAppN (applied ctors[j]) ys
            let equation ← mkEq lhs rhs
            let statement ← mkForallFVars (params ++ xs ++ ys) (mkNot equation)
            let proof ← withLocalDeclD `h equation fun h => do
              mkLambdaFVars (params ++ xs ++ ys ++ #[h]) (← mkNoConfusion (mkConst ``False) h)
            unless ← isDefEq (← inferType proof) statement do return none
            return some (statement, proof)
      if let some (statement, proof) := law then
        result := result.push { name := .str info.name s!"distinct_{i}_{j}_law", role := .law
                                statement, proof? := some proof }
  return result

/-- The generated injectivity theorems `c.inj` of the constructors with fields. -/
private def injectivityLaws (info : InductiveVal) : MetaM (Array Source) := do
  let env ← getEnv
  let levels := info.levelParams.map Level.param
  let mut result := #[]
  for ctor in info.ctors do
    let some (.ctorInfo c) := env.find? ctor | continue
    if c.numFields == 0 then continue
    let injName := ctor ++ `inj
    let some injInfo := env.find? injName | continue
    unless injInfo.levelParams.length == levels.length do continue
    let proof := mkConst injName levels
    result := result.push { name := .str ctor "inj_law", role := .law
                            statement := ← inferType proof, proof? := some proof }
  return result

/-- `0 = Nat.zero` and `∀ n, n + 1 = Nat.succ n`, by `rfl`. -/
private def natBridges : MetaM (Array Source) := do
  let nat := mkConst ``Nat
  let zero ← mkEq (mkNatLit 0) (mkConst ``Nat.zero)
  let succ ← withLocalDeclD `n nat fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]) (mkApp (mkConst ``Nat.succ) n))
  let zeroProof ← mkEqRefl (mkNatLit 0)
  let succProof ← withLocalDeclD `n nat fun n => do
    mkLambdaFVars #[n] (← mkEqRefl (← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]))
  let mut result := #[]
  for (name, statement, proof) in [(`Nat.zero_bridge, zero, zeroProof), (`Nat.succ_bridge, succ, succProof)] do
    if ← isDefEq (← inferType proof) statement then
      result := result.push { name, role := .bridge, statement, proof? := some proof }
  return result

/-- The datatypes that the statements and the local context mention. -/
private def mentioned (statements : Array Expr) (limit : Nat) : MetaM (Array InductiveVal) := do
  let found ← IO.mkRef (#[] : Array InductiveVal)
  let seen ← IO.mkRef (#[] : Array Name)
  let consider (e : Expr) : MetaM Unit := do
    let .const name _ := e | return
    if (← seen.get).contains name || (← found.get).size ≥ limit then return
    seen.modify (·.push name)
    if let some info ← (try datatype? name catch _ => pure none) then found.modify (·.push info)
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      Meta.forEachExpr (← instantiateMVars decl.type) consider
  for statement in statements do
    Meta.forEachExpr statement consider
  found.get

/-- The laws of the (at most `limit`) datatypes the sources mention, with the
`Nat` bridges if `Nat` is one of them. -/
def laws (sources : Array Source) (limit : Nat := 4) : MetaM (Array Source) := do
  unless vampire.datatypes.get (← getOptions) do return #[]
  let mut result := #[]
  for info in ← mentioned (sources.map (·.statement)) limit do
    let saved ← saveState
    try
      if let some law ← inductionLaw info then result := result.push law
      result := result ++ (← distinctnessLaws info) ++ (← injectivityLaws info)
      if info.name == ``Nat then result := result ++ (← natBridges)
    catch _ => saved.restore
  trace[vampire] "IR datatype laws: {result.map (·.name)}"
  return result

/-- Whether an IR constant type is `D₁ → … → Dₙ → c(T₀, …, Tₖ₋₁)` with
first-order sort domains. -/
private def constructorType (c k : Nat) (type : Ty) : Bool :=
  let (domains, result) := type.unArrows
  result == .con c ((List.range k).map .var) && domains.all Ty.isFirstOrderSort

/-- The datatypes of a problem's signature: type constructors interpreted as a
datatype `T` whose constructors are all in the signature, each with `T`'s
parameters as its type parameters. -/
def detect (problem : Problem) : MetaM (Array Datatype) := do
  unless vampire.datatypes.get (← getOptions) do return #[]
  let sig := problem.sig
  let mut result := #[]
  for (decl, c) in sig.tycons.zipIdx do
    let .const name _ := decl.interp.value | continue
    let some info ← (try datatype? name catch _ => pure none) | continue
    unless decl.arity == info.numParams do continue
    let ctors? := info.ctors.toArray.mapM fun ctor =>
      sig.consts.findIdx? fun d =>
        (d.interp.any fun i => i.value.isConstOf ctor) && d.tyParams == info.numParams &&
          constructorType c info.numParams d.type
    if let some ctors := ctors? then result := result.push { tycon := c, ctors }
  return result

end VampireHammer.IR.Datatypes
