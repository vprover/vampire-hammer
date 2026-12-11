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

/-- The inductive type `name`, if it is a datatype (see the module comment).
With `recursive := false`, instead a non-recursive one of the same shape (a
sum such as `Option α`, or an enumeration), whose constructor facts are
ordinary axioms (`sumFacts`). -/
def datatype? (name : Name) (recursive : Bool := true) : MetaM (Option InductiveVal) := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? name | return none
  unless info.isRec == recursive && info.numIndices == 0 && info.all == [name] &&
      info.numNested == 0 && !info.isUnsafe do
    return none
  if !recursive && info.ctors.length < 2 then return none
  if isStructure env name || isClass env name then return none
  -- A sum or enumeration gets its pairwise distinctness as facts (at most
  -- 120 for 16 constructors), each a small clause.
  unless 0 < info.ctors.length && info.ctors.length ≤ (if recursive then 8 else 16) do return none
  let levels := info.levelParams.map Level.param
  forallTelescopeReducing info.type fun params result => do
    unless params.size == info.numParams do return none
    -- Parameters and the type itself live in `Type _` (`Sum.{u, v}` in
    -- `Sort (max (u+1) (v+1))`).
    let .sort level := result | return none
    unless level.isNeverZero do return none
    for p in params do
      let .sort level ← whnfD (← inferType p) | return none
      unless level.isNeverZero do return none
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
private def mentioned (statements : Array Expr) (limit : Nat) (recursive : Bool := true) :
    MetaM (Array InductiveVal) := do
  let found ← IO.mkRef (#[] : Array InductiveVal)
  let seen ← IO.mkRef (#[] : Array Name)
  let consider (e : Expr) : MetaM Unit := do
    let .const name _ := e | return
    if (← seen.get).contains name || (← found.get).size ≥ limit then return
    seen.modify (·.push name)
    if let some info ← (try datatype? name recursive catch _ => pure none) then
      found.modify (·.push info)
      return
    -- A type synonym (`WithTop α := Option α`) stands for its datatype, which
    -- reification uses in its place.
    let some (.defnInfo defn) := (← getEnv).find? name | return
    let target? ← try
        forallTelescopeReducing defn.type fun params result => do
          unless result.isSort do return none
          let head := mkAppN (mkConst name (defn.levelParams.map Level.param)) params
          return (← whnfD head).getAppFn.constName?
      catch _ => pure none
    let some target := target? | return
    if (← seen.get).contains target then return
    seen.modify (·.push target)
    if let some info ← (try datatype? target recursive catch _ => pure none) then
      found.modify (·.push info)
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      Meta.forEachExpr (← instantiateMVars decl.type) consider
  for statement in statements do
    Meta.forEachExpr statement consider
  found.get

/-- `∃ x̄, body` over the free variables `xs`. -/
def mkExistsFVars (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut result := body
  for x in xs.reverse do
    result ← mkAppM ``Exists #[← mkLambdaFVars #[x] result]
  return result

/-- Introduce the witnesses of an existential, then prove its instantiated
body using `finish`. -/
def introExistsWitnesses (target : Expr) (ws : List Expr) (finish : Expr → MetaM Expr) :
    MetaM Expr := do
  match ws with
  | [] => finish target
  | w :: rest =>
    let .app (.app (.const ``Exists [u]) α) predicate := target
      | throwError "not an existential: {target}"
    let proof ← introExistsWitnesses (predicate.beta #[w]).headBeta rest finish
    return mkApp4 (.const ``Exists.intro [u]) α predicate w proof

/-- Prove `∃ z̄, value = c z̄` with witnesses `ws` and reflexivity. -/
def introWitnesses (target : Expr) (ws : List Expr) : MetaM Expr :=
  introExistsWitnesses target ws fun target => do
    let some (_, lhs, _) := target.eq? | throwError "not an equation: {target}"
    mkExpectedTypeHint (← mkEqRefl lhs) target

/-- `p₁ ∨ (p₂ ∨ … ∨ pₙ)` for nonempty `parts`. -/
def rightOr (parts : Array Expr) : Expr := Id.run do
  let mut result := parts.back!
  for part in (parts.extract 0 (parts.size - 1)).reverse do
    result := mkApp2 (mkConst ``Or) part result
  return result

/-- Exhaustiveness of a datatype `T`:
`∀ ps (x : T ps), (∃ ȳ₁, x = c₁ ȳ₁) ∨ … ∨ (∃ ȳₙ, x = cₙ ȳₙ)`, by `casesOn`. -/
private def exhaustivenessFact (info : InductiveVal) : MetaM (Option Source) := do
  let levels := info.levelParams.map Level.param
  let ctors := info.ctors.toArray
  forallTelescopeReducing info.type fun params _ => do
    let self := mkAppN (mkConst info.name levels) params
    withLocalDeclD `x self fun x => do
      -- The disjunct of constructor `i` at the scrutinee `s`.
      let disjunct (s : Expr) (ctor : Name) : MetaM Expr := do
        let applied := mkAppN (mkConst ctor levels) params
        forallTelescopeReducing (← inferType applied) fun ys _ => do
          mkExistsFVars ys (← mkEq s (mkAppN applied ys))
      let disjunction (s : Expr) : MetaM Expr := return rightOr (← ctors.mapM (disjunct s))
      let motive ← mkLambdaFVars #[x] (← disjunction x)
      let mut minors := #[]
      for hi : i in [:ctors.size] do
        let applied := mkAppN (mkConst ctors[i] levels) params
        let minor ← forallTelescopeReducing (← inferType applied) fun ys _ => do
          let value := mkAppN applied ys
          let parts ← ctors.mapM (disjunct value)
          let mut proof ← introWitnesses parts[i]! ys.toList
          -- Inject into the right-nested disjunction at position `i`.
          if i + 1 < ctors.size then
            proof := mkApp3 (mkConst ``Or.inl) parts[i]! (rightOr (parts.extract (i + 1) parts.size)) proof
          for j in (List.range i).reverse do
            proof := mkApp3 (mkConst ``Or.inr) parts[j]! (rightOr (parts.extract (j + 1) parts.size)) proof
          mkLambdaFVars ys proof
        minors := minors.push minor
      let proof ← mkAppOptM (mkCasesOnName info.name)
        ((params.map some) ++ #[some motive, some x] ++ minors.map some)
      let statement ← mkForallFVars (params.push x) (← disjunction x)
      let proof ← mkLambdaFVars (params.push x) proof
      unless !proof.hasMVar && (← isDefEq (← inferType proof) statement) do return none
      -- The minor premises too: `inferType` of `casesOn` does not check them.
      Meta.check proof
      return some { name := .str info.name "exhaustive_fact", role := .axiom, statement,
                    proof? := some proof }

/-- The constructor facts of the (at most `limit`) non-recursive datatypes the
sources mention, directly or through a type synonym (`WithTop α := Option α`):
exhaustiveness, distinctness and injectivity, as ordinary axioms. A sum or
enumeration keeps its ordinary encoding (no `datatype` declaration), so without
them the prover knows nothing of `none`, `some` and `⊤ : WithTop α`. -/
def sumFacts (sources : Array Source) (limit : Nat := 4) : MetaM (Array Source) := do
  unless vampire.datatypes.get (← getOptions) do return #[]
  let mut result := #[]
  for info in ← mentioned (sources.map (·.statement)) limit (recursive := false) do
    -- Integers are written with numerals and arithmetic, never with
    -- `Int.ofNat`/`Int.negSucc`: facts about those would only add clauses.
    if info.name == ``Int then continue
    let saved ← saveState
    try
      if let some fact ← exhaustivenessFact info then result := result.push fact
      let asAxiom (law : Source) : Source :=
        { law with role := .axiom
                   name := .str law.name.getPrefix (law.name.getString!.replace "_law" "_fact") }
      result := result ++ ((← distinctnessLaws info) ++ (← injectivityLaws info)).map asAxiom
    catch _ => saved.restore
  trace[vampire] "IR sum facts: {result.map (·.name)}"
  return result

private structure ObservedEquality where
  statement : Expr
  type : Expr
  lhs : Expr
  rhs : Expr

private def hasPackedPayload (e : Expr) : Bool :=
  (e.find? fun part => match part with
    | .proj n 1 _ => n == ``Sigma || n == ``PSigma
    | _ => part.isConstOf ``Sigma.snd || part.isConstOf ``PSigma.snd).isSome

private def certifyEqualityFact (name : Name) (statement : Expr) (build : MetaM Expr) :
    MetaM (Option Source) := do
  let saved ← saveState
  try
    let proof ← instantiateMVars (← build)
    if !proof.hasMVar && (← isDefEq (← inferType proof) statement) then
      Meta.check proof
      return some {name, statement, proof? := some proof}
  catch ex =>
    if ex.isInterrupt then throw ex
  saved.restore
  return none

/-- Preserve the constructor and projection congruence of packed indexed
pairs. The dependent payload can be compared heterogeneously at
construction, or projected to a common carrier before being compared. -/
def packedEqualityFacts (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let heterogeneous := sources.any fun s => (s.statement.find? (·.isConstOf ``HEq)).isSome
  unless heterogeneous || sources.any (hasPackedPayload ·.statement) do return #[]
  let observed ← IO.mkRef (#[] : Array ObservedEquality)
  let observationLimit := 4 * limit
  for source in sources do
    if (← observed.get).size ≥ observationLimit then break
    source.statement.forEach fun e => do
      let candidates ← observed.get
      if candidates.size ≥ observationLimit || e.hasLooseBVars || e.hasMVar then return
      let some (type, lhs, rhs) := e.eq? | return
      unless candidates.any (·.statement == e) do
        observed.modify (·.push {statement := e, type, lhs, rhs})
  let equations ← observed.get
  let mut result := #[]
  for eq in equations do
    if result.size ≥ limit then break
    unless eq.type.isAppOfArity ``PSigma 2 || eq.type.isAppOfArity ``Sigma 2 do continue
    if heterogeneous then
      let sigma := eq.type.isAppOf ``Sigma
      let ctor := if sigma then ``Sigma.mk else ``PSigma.mk
      if eq.lhs.isAppOfArity ctor 4 && eq.rhs.isAppOfArity ctor 4 then
        let tags ← mkEq eq.lhs.appFn!.appArg! eq.rhs.appFn!.appArg!
        let payloads ← mkHEq eq.lhs.appArg! eq.rhs.appArg!
        let statement ← mkArrow tags (← mkArrow payloads eq.statement)
        let name := (`packed_constructor_congruence).appendIndexAfter result.size
        let theoremName := if sigma then ``Sigma.ext else ``PSigma.ext
        if let some fact ← certifyEqualityFact name statement
            (mkAppOptM theoremName #[none, none, eq.lhs, eq.rhs]) then
          result := result.push fact
    for projected in equations do
      if result.size ≥ limit then break
      unless hasPackedPayload projected.lhs && hasPackedPayload projected.rhs do continue
      unless (projected.lhs.find? (· == eq.lhs)).isSome &&
          (projected.rhs.find? (· == eq.rhs)).isSome do continue
      let statement ← mkArrow eq.statement projected.statement
      let name := (`packed_projection_congruence).appendIndexAfter result.size
      if let some fact ← certifyEqualityFact name statement (do
          let projection ← withLocalDeclD `packed eq.type fun packed => do
            let lhs := projected.lhs.replace fun e => if e == eq.lhs then some packed else none
            let rhs := projected.rhs.replace fun e => if e == eq.rhs then some packed else none
            unless ← isDefEq lhs rhs do throwError "different projections of the packed pair"
            mkLambdaFVars #[packed] lhs
          mkAppOptM ``congrArg #[none, none, eq.lhs, eq.rhs, projection]) then
        result := result.push fact
  trace[vampire] "IR packed equality: {result.map (·.name)}"
  return result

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
