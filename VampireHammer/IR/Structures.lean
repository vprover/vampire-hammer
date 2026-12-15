import Lean
import VampireHammer.IR.Instances
import VampireHammer.Lemma
import VampireHammer.UnfoldingPlan
import VampireHammer.Export.SearchBudget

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

/-- Export `¬ IsEmpty α` from a source that establishes `Nonempty α`.
Keep the source's binders and emit the bridge only in problems mentioning
`IsEmpty`, which is supplied by mathlib. -/
def nonemptyLaws (sources : Array Source) : MetaM (Array Source) := do
  unless sources.any (fun s => (s.statement.find? (·.isConstOf `IsEmpty)).isSome) do return #[]
  let mut result := #[]
  for source in sources do
    let some evidence := source.proof? | continue
    let law? ← forallTelescope source.statement fun xs conclusion => do
      let .app (.const ``Nonempty _) type := conclusion.consumeMData | return none
      let isEmpty ← mkAppM `IsEmpty #[type]
      let proof ← withLocalDeclD `empty isEmpty fun empty => do
        let eliminate ← withLocalDeclD `x type fun x => do
          mkLambdaFVars #[x] (← mkAppOptM `IsEmpty.false #[some type, some empty, some x])
        mkLambdaFVars #[empty] (← mkAppM ``Nonempty.elim #[mkAppN evidence xs, eliminate])
      let statement ← mkForallFVars xs (mkNot isEmpty)
      return some {
        name := .str source.name "not_isEmpty"
        statement
        proof? := some (← mkLambdaFVars xs proof) }
    if let some law := law? then
      unless (sources ++ result).any (·.statement == law.statement) do
        result := result.push law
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

/-- Match a constructor against the observed indices of a relation. All data
fields must be determined by the indices. Only proof obligations may remain,
and those become antecedents of the exported implication. -/
private def relationIntro? (ctor target : Expr) : MetaM (Option Expr) :=
    withoutModifyingState <| withNewMCtxDepth do
  let (fields, _, result) ← forallMetaTelescope (← inferType ctor)
  unless ← withReducible <| isDefEq result target do return none
  let rec finish (args : List Expr) (proof : Expr) : MetaM (Option Expr) := do
    match args with
    | [] => return some proof
    | arg :: rest =>
      let value ← instantiateMVars arg
      if !value.hasMVar then return ← finish rest (mkApp proof value)
      unless value.isMVar do return none
      let premise ← instantiateMVars (← inferType value)
      if premise.hasMVar || !(← isProp premise) then return none
      withLocalDeclD `h premise fun h => do
        let some body ← finish rest (mkApp proof h) | return none
        return some (← mkLambdaFVars #[h] body)
  finish fields.toList ctor

/-- A class projection such as `LE.le` can reduce to an indexed predicate.
Match its constructors on the reduced type, but state their conclusion with
the original projection so it also matches the first-order conjecture. -/
private def relationView (e : Expr) (budget : Export.SearchBudget) : MetaM Expr := do
  let .const name _ := e.getAppFn | return e
  let env ← getEnv
  unless env.isProjectionFn name do return e
  let some decl := env.find? name | return e
  unless decl.type.getForallBody.isProp && decl.type.getNumHeadForalls == e.getAppNumArgs do return e
  return (← budget.run (whnf e)).getD e

private def withConclusion (statement target : Expr) : Expr :=
  match statement with
  | .forallE n type body bi => .forallE n type (withConclusion body target) bi
  | _ => target

/-- An indexed predicate can have several constructors and no defining
equation. For example, at `Prod.Lex r s x x` the left constructor gives
`r x.1 x.1 → Prod.Lex r s x x`. Use the constructor itself as the proof,
without searching the environment for a characterization theorem. -/
def relationIntros (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let env ← getEnv
  let facts ← IO.mkRef (#[] : Array Source)
  let budget ← Export.SearchBudget.create 1200
  for source in sources do
    unless source.role == .negatedConjecture do continue
    source.statement.forEach fun e => do
      unless e.isApp && !e.hasLooseBVars && !e.hasMVar do return
      let view ← relationView e budget
      let .const name levels := view.getAppFn | return
      let some (.inductInfo info) := env.find? name | return
      unless info.numIndices > 0 && !info.isRec && info.ctors.length ≤ 4 &&
          info.type.getForallBody.isProp && view.getAppNumArgs == info.numParams + info.numIndices do return
      if name == ``Eq || name == ``HEq then return
      let params := view.getAppArgs.extract 0 info.numParams
      for ctor in info.ctors do
        if (← facts.get).size >= limit || (← budget.exhausted) then return
        let constructor := mkAppN (mkConst ctor levels) params
        let some (some (statement, proof)) ← budget.run (do
            let some proof ← relationIntro? constructor view | return none
            check proof
            let type ← inferType proof
            let statement := if view == e then type else withConclusion type e
            unless ← isDefEq type statement do return none
            return some (statement, proof)) | continue
        let i := (← facts.get).size
        facts.modify (·.push { name := .str ctor s!"intro_{i}", statement, proof? := some proof })
  facts.get

/-- Constructor heads at the parameters of a small, unindexed inductive.
Return whether the type is a plain enumeration such as `Bool`. -/
private def caseConstructors? (type : Expr) : MetaM (Option (Array Expr × Bool)) := do
  let type ← whnfR type
  let .const name levels := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  unless info.numIndices == 0 && !info.isRec && info.ctors.length ≤ 4 do return none
  let env ← getEnv
  let enumeration := info.numParams == 0 && info.ctors.all fun ctor =>
    match env.find? ctor with | some (.ctorInfo c) => c.numFields == 0 | _ => false
  unless enumeration || info.ctors.length > 1 do return none
  return some (info.ctors.toArray.map fun ctor => mkAppN (mkConst ctor levels) type.getAppArgs,
    enumeration)

/-- A match on a symbolic argument can still have a determined value when
every constructor branch computes to the same result. Prove that equation
by cases in Lean, so replay needs no existential constructor witnesses. -/
private def commonBranchEquation? (application : Expr) (index : Nat) : MetaM (Option Source) := do
  let args := application.getAppArgs
  let some scrutinee := args[index]? | return none
  unless scrutinee.isFVar do return none
  let type ← whnfD (← inferType scrutinee)
  let some (ctors, _) ← caseConstructors? type | return none
  let lhs (e : Expr) := mkAppN application.getAppFn (args.set! index e)
  let mut result := none
  let mut branches := #[]
  for ctor in ctors do
    let branch? ← forallTelescope (← inferType ctor) fun fields _ => do
      let branch := lhs (mkAppN ctor fields)
      let rhs ← whnfD branch
      if rhs == branch || rhs.sizeWithoutSharing > application.sizeWithoutSharing ||
          rhs.hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then return none
      if let some previous := result then
        unless ← withNewMCtxDepth (isDefEq previous rhs) do return none
      let proof ← mkEqRefl branch
      let proof ← mkExpectedTypeHint proof (← mkEq branch (result.getD rhs))
      return some (rhs, ← mkLambdaFVars fields proof)
    let some (rhs, proof) := branch? | return none
    result := some (result.getD rhs)
    branches := branches.push proof
  let some rhs := result | return none
  let motive ← withLocalDeclD `scrutinee type fun x => do
    mkLambdaFVars #[x] (← mkEq (lhs x) rhs)
  let cases := mkCasesOnName type.getAppFn.constName!
  let proof ← mkAppOptM cases (type.getAppArgs.map some ++
    #[some motive, some scrutinee] ++ branches.map some)
  let statement ← mkEq application rhs
  unless !proof.hasMVar && (← withNewMCtxDepth (isDefEq (← inferType proof) statement)) do
    return none
  let name := application.getAppFn.constName! ++ `common_branch
  return some { name, statement, proof? := some proof }

/-- The *case equations* of the definitions the statements apply: for a
non-recursive definition `f` and an explicit argument of a small inductive
type, `∀ xs, f … (c fields) … = r` for branches that compute. This lets
Vampire specialize a retained application with an unknown scrutinee.
Only equations whose right side no longer applies a recursor or matcher are
kept (at most `limit` definitions). -/
def constructorEquations (sources : Array Source) (limit : Nat := 8) : MetaM (Array Source) := do
  let env ← getEnv
  -- Constructor reduction is below every unfolding boundary.
  let plan := SourceNormalization.unfoldMode (← getOptions) != .perFact
  let found ← IO.mkRef (#[] : Array Name)
  let applications ← IO.mkRef ({} : Std.HashMap Name (Array Expr))
  for source in sources do
    Meta.forEachExpr source.statement fun e => do
      let .const name _ := e | return
      if (← found.get).size ≥ limit || (← found.get).contains name then return
      let some (.defnInfo info) := env.find? name | return
      if (← isInstance name) || (← getProjectionFnInfo? name).isSome then return
      if info.value.find? (·.isConstOf name) |>.isSome then return
      found.modify (·.push name)
  if plan then
    let names ← found.get
    for source in sources do
      Meta.forEachExpr source.statement fun e => do
        unless e.isApp && !e.hasLooseBVars do return
        let some name := e.getAppFn.constName? | return
        unless names.contains name do return
        let seen := (← applications.get).getD name #[]
        if seen.size < 8 && !seen.contains e then
          applications.modify (·.insert name (seen.push e))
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
          let some (ctors, enumeration) ← caseConstructors? (← inferType xs[i]) | continue
          unless enumeration || plan do continue
          let others := xs.eraseIdxIfInBounds i
          if ← others.anyM (fun x => return (← inferType x).containsFVar xs[i].fvarId!) then continue
          let before := equations.size
          for ctor in ctors do
            let equation? ← forallTelescope (← inferType ctor) fun fields _ => do
              let args := xs.set! i (mkAppN ctor fields)
              let lhs := mkAppN (mkConst name levels) args
              let rhs? ← if enumeration then
                  some <$> (Core.betaReduce (← withTransparency .default <| whnf lhs))
                else UnfoldingPlan.reduceConstructorApp? lhs
              let some rhs := rhs? | return none
              if rhs == lhs || internal rhs then return none
              let binders := others ++ fields
              let statement ← mkForallFVars binders (← mkEq lhs rhs)
              let proof ← mkLambdaFVars binders (← mkEqRefl lhs)
              unless ← isDefEq (← inferType proof) statement do return none
              let ctorName := ctor.getAppFn.constName!.getString!
              return some ({ name := .str name s!"{ctorName}_case", statement, proof? := some proof } : Source)
            if let some equation := equation? then equations := equations.push equation
          if plan && equations.size == before + ctors.size then
            for application in (← applications.get).getD name #[] do
              if application.getAppNumArgs != xs.size then continue
              let saved ← saveState
              try
                if let some equation ← commonBranchEquation? application i then
                  unless equations.any (·.statement == equation.statement) do
                    equations := equations.push equation
              catch error =>
                saved.restore
                if error.isInterrupt || error.isRuntime then throw error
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
