import Lean
import VampireHammer.IR.Instances
import VampireHammer.Lemma

/-!
# Structure laws

The prover sees a structure's constructor and projections as unrelated
symbols. For every structure the problem mentions (through a projection, its
constructor, or a binder or local of its type), export its laws, polymorphic
over the structure's parameters and proved by `rfl`:

* **eta**: `∀ ps (x : S ps), S.mk ps (x.1) … (x.n) = x`;
* **projections**: `∀ ps f₁ … fₙ, (S.mk ps f₁ … fₙ).i = fᵢ`.

These are the facts the former lean-auto route derived from its
inductive-type information.
Only structures whose fields are all independent data (no proofs, no types,
no field type depending on another field) get them; classes do not.
-/

namespace VampireHammer.IR.Structures

open Lean Meta

/-- The structure (not class) that `type` is an application of, if any. -/
private def structureOf? (type : Expr) : MetaM (Option Name) := do
  let .const name _ := (← whnfR type).getAppFn | return none
  unless isStructure (← getEnv) name do return none
  if isClass (← getEnv) name then return none
  return some name

/-- The structures that the statements mention. -/
private def mentioned (statements : Array Expr) (limit : Nat) : MetaM (Array Name) := do
  let found ← IO.mkRef (#[] : Array Name)
  let add (name : Name) : MetaM Unit := do
    if (← found.get).size < limit && !(← found.get).contains name then
      found.modify (·.push name)
  let addType (type : Expr) : MetaM Unit := do
    if let some name ← (try structureOf? type catch _ => pure none) then add name
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do addType decl.type
  for statement in statements do
    Meta.forEachExpr statement fun e => do
      match e with
      | .const name _ =>
        if let some info ← getProjectionFnInfo? name then
          if let some (.ctorInfo ctor) := (← getEnv).find? info.ctorName then
            if !info.fromClass then add ctor.induct
        else if let some (.ctorInfo ctor) := (← getEnv).find? name then
          if isStructure (← getEnv) ctor.induct && !isClass (← getEnv) ctor.induct then
            add ctor.induct
      | .forallE _ d _ _ | .lam _ d _ _ =>
        unless d.hasLooseBVars do addType d
      | _ => pure ()
  found.get

/-- The eta and projection laws of a structure, or none if its fields are not
all independent data. -/
private def laws (name : Name) : MetaM (Array Source) := do
  let some (.inductInfo info) := (← getEnv).find? name | return #[]
  let [ctor] := info.ctors | return #[]
  let levels := info.levelParams.map Level.param
  let fieldNames := getStructureFields (← getEnv) name
  if fieldNames.isEmpty || fieldNames.size > 8 then return #[]
  forallTelescopeReducing info.type fun params _ => do
    let type := mkAppN (mkConst name levels) params
    let constructor := mkAppN (mkConst ctor levels) params
    forallTelescopeReducing (← inferType constructor) fun fields _ => do
      unless fields.size == fieldNames.size do return #[]
      for field in fields do
        let fieldType ← inferType field
        if (← isProp fieldType) || (← isType field) then return #[]
        if fieldType.hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then return #[]
      let mut result := #[]
      -- Eta.
      let eta ← withLocalDeclD `x type fun x => do
        let projections ← fieldNames.mapM (mkProjection x ·)
        let statement ← mkForallFVars (params.push x)
          (← mkEq (mkAppN constructor projections) x)
        let proof ← mkLambdaFVars (params.push x) (← mkEqRefl x)
        unless ← isDefEq (← inferType proof) statement do return none
        return some (statement, proof)
      if let some (statement, proof) := eta then
        result := result.push { name := .str name "eta_law", statement, proof? := some proof }
      -- Projections of the constructor.
      let value := mkAppN constructor fields
      for (fieldName, field) in fieldNames.zip fields do
        let projection ← mkProjection value fieldName
        let statement ← mkForallFVars (params ++ fields) (← mkEq projection field)
        let proof ← mkLambdaFVars (params ++ fields) (← mkEqRefl field)
        unless ← isDefEq (← inferType proof) statement do continue
        result := result.push
          { name := .str name s!"{fieldName}_law", statement, proof? := some proof }
      return result

/-- The laws of the (at most `limit`) structures the sources mention. -/
def structureLaws (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let mut result := #[]
  for name in ← mentioned (sources.map (·.statement)) limit do
    let saved ← saveState
    try result := result ++ (← laws name)
    catch _ => saved.restore
  trace[vampire] "IR structure laws: {result.map (·.name)}"
  return result

/-- The *introduction laws* of the Prop-valued structures and classes that the
statements mention: the constructor's type
`∀ ps, field₁ → … → fieldₙ → S ps`, proved by the constructor, if every field
is a proposition independent of the other fields. The projections (the other
direction) come from the premises; without the constructor a prover cannot
show that a property or class holds from its fields (`IsDomain α` from
`IsCancelMulZero α` and `Nontrivial α`). At most `limit`. -/
def introLaws (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let env ← getEnv
  let found ← IO.mkRef (#[] : Array Name)
  for source in sources do
    Meta.forEachExpr source.statement fun e => do
      let .const name _ := e | return
      if (← found.get).size ≥ limit || (← found.get).contains name then return
      unless isStructure env name do return
      -- Connectives are built into the prover.
      if [``And, ``Iff, ``True].contains name then return
      let some (.inductInfo info) := env.find? name | return
      let propValued ← forallTelescopeReducing info.type fun _ result => return result.isProp
      if propValued then found.modify (·.push name)
  let mut result := #[]
  for name in ← found.get do
    let some (.inductInfo info) := env.find? name | continue
    let [ctor] := info.ctors | continue
    let some (.ctorInfo ctorInfo) := env.find? ctor | continue
    let levels := info.levelParams.map Level.param
    let ok ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let fields := xs.extract info.numParams xs.size
      if fields.isEmpty then return false
      for field in fields do
        let type ← inferType field
        unless ← isProp type do return false
        if type.hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then return false
      return true
    if ok then
      result := result.push { name := .str name "intro_law", statement := ctorInfo.type
                              proof? := some (mkConst ctor levels) }
  trace[vampire] "IR introduction laws: {result.map (·.name)}"
  return result

/-- Whether `type` is an enumeration type: an inductive type without
parameters whose constructors take no arguments (`Bool`). -/
private def enumeration? (type : Expr) : MetaM (Option (List Name)) := do
  let .const name _ := (← whnfR type) | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  unless info.numParams == 0 && info.numIndices == 0 && !info.isRec do return none
  for ctor in info.ctors do
    let some (.ctorInfo c) := (← getEnv).find? ctor | return none
    unless c.numFields == 0 do return none
  return some info.ctors

/-- The *case equations* of the definitions the statements apply: for a
non-recursive definition `f` and an explicit argument of an enumeration type,
`∀ xs, f … c … = r` for each constructor `c`, where `r` is `f … c …` reduced,
proved by `rfl`: `true && y = y`, `false && y = false`, `!true = false`. The
prover sees `f` as an uninterpreted symbol; with these and the exhaustiveness
of the type it can compute with it. Only equations whose right side no longer
applies a recursor or matcher are kept (at most `limit` definitions). -/
def enumerationEquations (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let env ← getEnv
  let found ← IO.mkRef (#[] : Array Name)
  for source in sources do
    Meta.forEachExpr source.statement fun e => do
      let .const name _ := e | return
      if (← found.get).size ≥ limit || (← found.get).contains name then return
      let some (.defnInfo info) := env.find? name | return
      if (← isInstance name) || (← getProjectionFnInfo? name).isSome then return
      if info.value.find? (·.isConstOf name) |>.isSome then return
      found.modify (·.push name)
  let internal (e : Expr) : Bool := (e.find? fun e => match e with
    | .const n _ => isRecCore env n || isCasesOnRecursor env n || isMatcherCore env n
    | _ => false).isSome
  let mut result := #[]
  for name in ← found.get do
    let some info := env.find? name | continue
    let levels := info.levelParams.map Level.param
    let saved ← saveState
    try
      let equations ← forallTelescopeReducing info.type fun xs body => do
        if (← isProp body) || xs.size > 4 then return #[]
        let mut equations := #[]
        for h : i in [:xs.size] do
          if !(← xs[i].fvarId!.getBinderInfo).isExplicit then continue
          let some ctors ← enumeration? (← inferType xs[i]) | continue
          if ctors.length > 4 then continue
          for ctor in ctors do
            let others := xs.eraseIdxIfInBounds i
            let args := xs.set! i (mkConst ctor)
            let lhs := mkAppN (mkConst name levels) args
            let rhs ← Core.betaReduce (← withTransparency .default <| whnf lhs)
            if rhs == lhs || internal rhs then continue
            let statement ← mkForallFVars others (← mkEq lhs rhs)
            let proof ← mkLambdaFVars others (← mkEqRefl lhs)
            unless ← isDefEq (← inferType proof) statement do continue
            equations := equations.push
              ({ name := .str name s!"{ctor.getString!}_case", statement, proof? := some proof } : Source)
        return equations
      result := result ++ equations
    catch _ => saved.restore
  trace[vampire] "IR case equations: {result.map (·.name)}"
  return result

/-- With opaque sets (`Set α` a sort, `x ∈ s` membership), the laws that
connect sets and membership, if the sources mention sets: extensionality
(`Set.ext`) and membership in a set-builder set (`Set.mem_setOf_eq`; the
reifier writes a predicate compared with a set as `{x | …}`). Polymorphic,
from Mathlib's declarations; none without Mathlib. -/
def setLaws (sources : Array Source) : MetaM (Array Source) := do
  let mentions (e : Expr) := (e.find? (·.isConstOf `Set)).isSome
  -- Sets may occur only in the types of locals (`s : Set β` used as `s x`).
  let locals ← (← getLCtx).foldlM (init := false) fun found decl =>
    return found || (!decl.isImplementationDetail && mentions decl.type)
  unless locals || sources.any (mentions ·.statement) do return #[]
  let mut result := #[]
  let env ← getEnv
  let membership := if env.contains `Set.mem_ofPred_eq then `Set.mem_ofPred_eq else `Set.mem_setOf_eq
  for name in [`Set.ext, membership] do
    let some info := env.find? name | continue
    let levels := info.levelParams.map Level.param
    -- `fun y => p y` in the statement is `p`.
    let statement ← Core.transform info.type (post := fun e => return .done e.eta)
    result := result.push
      { name := .str name "set_law", statement, proof? := some (mkConst name levels) }
  return result

/-- A closed numeral `@OfNat.ofNat T n inst` of a closed type, with `n`. -/
private def numeral? (e : Expr) : Option Nat := do
  guard (e.isAppOfArity ``OfNat.ofNat 3 && !e.hasLooseBVars && !e.hasFVar && !e.hasMVar)
  let .lit (.natVal n) := e.getArg! 1 |>.consumeMData | none
  return n

/-- `p` or `¬ p`, decided by evaluation: `of_decide_eq_true rfl` or
`of_decide_eq_false rfl`, if `p` has a `Decidable` instance whose decision
reduces to a Boolean constant. -/
private def decided? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let decision := mkApp2 (mkConst ``Decidable.decide) p inst
  let value ← withAtLeastTransparency .default <| whnf decision
  if value.isConstOf ``Bool.true then
    let proof := mkApp3 (mkConst ``of_decide_eq_true) p inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    return some (p, proof)
  if value.isConstOf ``Bool.false then
    let proof := mkApp3 (mkConst ``of_decide_eq_false) p inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    return some (mkNot p, proof)
  return none

/-- *Numeral facts*: for the closed numerals of each type in the problem (at
most `limit` per type), the decided comparisons of each pair, `a = b` (as
`a ≠ b`), `a < b` and `a ≤ b` or their negations, where the type has these
relations with a decision that evaluates (`ℕ`, `ℤ`, `Fin n`; not `ℝ`). The
prover cannot evaluate literals: `0 < 2` is otherwise not a consequence of
the problem. Proved by `decide`'s kernel evaluation. -/
def numeralFacts (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let found ← IO.mkRef (#[] : Array Expr)
  for source in sources do
    Meta.forEachExpr source.statement fun e => do
      let some n := numeral? e | return
      if n > 4096 then return
      let known ← found.get
      if known.contains e then return
      let type := e.getArg! 0
      if (known.filter (·.getArg! 0 == type)).size ≥ limit then return
      found.modify (·.push e)
  let numerals ← found.get
  let mut facts : Array Source := #[]
  for a in numerals do
    for b in numerals do
      if a == b || a.getArg! 0 != b.getArg! 0 then continue
      let relations : List (Name × Bool) := [(``LT.lt, true), (``LE.le, true), (``Eq, false)]
      for (relation, ordered) in relations do
        -- Equality is symmetric: one fact per unordered pair.
        if !ordered && (numeral? a).get! > (numeral? b).get! then continue
        let saved ← saveState
        -- Evaluation is bounded (`try` does not catch the heartbeat limit).
        let fact? ← tryCatchRuntimeEx
            (withMaxHeartbeats 200 do
              let p ← mkAppM relation #[a, b]
              decided? p)
            fun error => do
              if error.isInterrupt then throw error
              pure none
        let some (statement, proof) := fact? | saved.restore; continue
        unless ← isDefEq (← inferType proof) statement do saved.restore; continue
        facts := facts.push
          { name := Name.mkSimple s!"numeral_fact_{facts.size}", statement, proof? := some proof }
  return facts

end VampireHammer.IR.Structures
