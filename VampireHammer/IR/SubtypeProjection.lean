import VampireHammer.IR.Instances
import VampireHammer.Export.ProjectionDefinitions
import VampireHammer.Export.SearchBudget

/-! Project an observed subtype equality only when its data field computes. -/

namespace VampireHammer.IR.SubtypeProjection

open Lean Meta

private def subtype? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfD type
  return if type.isAppOfArity ``Subtype 2 then some type else none

/-- Expose a local subtype value's constructor so a match on it can reduce.
The constructor is definitionally equal to the original value. -/
private def etaSubtypeLocal (value : Expr) : MetaM Expr := do
  unless value.isFVar do return value
  let some type ← subtype? (← inferType value) | return value
  let levels := type.getAppFn.constLevels!
  let args := type.getAppArgs
  let val := mkAppN (mkConst ``Subtype.val levels) (args.push value)
  let property := mkAppN (mkConst ``Subtype.property levels) (args.push value)
  return mkAppN (mkConst ``Subtype.mk levels) (args.push val |>.push property)

private def projected? (value : Expr) : Option Expr :=
  match value with
  | .proj ``Subtype 0 x => some x
  | _ => if value.isAppOfArity ``Subtype.val 3 then some value.appArg! else none

/-- A projected subtype element carries evidence of its predicate. Keep the
original spelling for membership rules and also expose computed predicates
(e.g. membership in a complement). Only use values present in this export. -/
def observedProperties (sources : Array Source) : MetaM (Array Source) := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let out ← IO.mkRef (#[] : Array Source)
  for source in sources do
    -- Keep binders closed so the loose-variable check below excludes
    -- projections whose values would escape the traversal's scope.
    source.statement.forEach fun e => do
      let some x := projected? e | return
      if x.hasLooseBVars || x.hasMVar || (← seen.get).contains x then return
      seen.modify (·.insert x)
      let proof ← mkAppM ``Subtype.property #[x]
      let predicate ← Core.betaReduce (← inferType proof)
      let reduced ← whnfD predicate
      let reduced ← match reduced with
        | .forallE _ domain (.const ``False _) _ => pure (mkNot (← whnfD domain))
        | _ => pure reduced
      for statement in #[predicate, reduced] do
        if sources.any (·.statement == statement) || (← out.get).any (·.statement == statement) then
          continue
        unless ← isDefEq (← inferType proof) statement do continue
        let name := Name.mkSimple s!"observed_property_{(← out.get).size}"
        out.modify (·.push { name, statement, proof? := some proof })
  return ← out.get

/-- Reduce a data projection, including a direct alias of that projection.
The calculation stops at the data field, retaining its operation symbols. -/
private def reduceProjection? (expression : Expr) : MetaM (Option Expr) := do
  let value? ← match projected? expression with
    | some value => pure (some value)
    | none =>
      unless expression.isApp && expression.getAppFn.isConst do return none
      let unfolded ← unfoldDefinition? expression
      pure (unfolded.bind (projected? ∘ Expr.headBeta))
  let some value := value? | return none
  let value := value.headBeta
  unless value.isApp do return none
  let reduced ← whnfD (mkAppN value.getAppFn (← value.getAppArgs.mapM etaSubtypeLocal))
  unless reduced.isAppOfArity ``Subtype.mk 4 do return none
  return some reduced.getAppArgs[2]!

/-- Rewrite the negated equality of an observed subtype to its data equality.
Require an actual computational reduction before changing the exported goal. -/
def encodeGoal (source : Source) : MetaM Source := do
  unless source.role == .negatedConjecture &&
      vampire.projectionDefinitions.get (← getOptions) do return source
  let some proof := source.proof? | return source
  let .app (.const ``Not _) target := source.statement.headBeta.consumeMData | return source
  let some (type, lhs, rhs) := target.eq? | return source
  if lhs == rhs || !(lhs.isApp || rhs.isApp) then return source
  let budget ← Export.SearchBudget.create 192
  let result ← budget.run <| withNewMCtxDepth do
    let some type ← subtype? type | return source
    let parameters := type.getAppArgs
    let levels := type.getAppFn.constLevels!
    let project := mkAppN (mkConst ``Subtype.val levels) parameters
    let left := mkApp project lhs
    let right := mkApp project rhs
    let leftRoot ← reduceProjection? left
    let rightRoot ← reduceProjection? right
    unless leftRoot.isSome || rightRoot.isSome do return source
    let normalize e : MetaM Expr := Meta.transform e (skipConstInApp := true) (pre := fun expr => do
      if let some reduced ← reduceProjection? expr then return .visit reduced
      return .continue)
    let left' ← normalize (leftRoot.getD left)
    let right' ← normalize (rightRoot.getD right)
    let original ← mkEq left right
    let projected ← mkEq left' right'
    unless ← isDefEq original projected do return source
    let same := mkAppN (mkConst ``Subtype.ext_iff levels) (parameters ++ #[lhs, rhs])
    let proof ← withLocalDeclD `points projected fun points => do
      let equality ← mkAppM ``Iff.mpr #[same, ← mkExpectedTypeHint points original]
      mkLambdaFVars #[points] (mkApp proof equality)
    let statement := mkNot projected
    unless ← isDefEq (← inferType proof) statement do return source
    trace[vampire] "IR projected subtype equality: {statement}"
    return { source with statement, proof? := some proof }
  return result.getD source

/-- Expose a closed data operation through a computing subtype projection
when its projected operation occurs in a selected source. Proof-bearing
arguments may be reduced to their constructors to align dependent indices. -/
private def operationValue? (expression : Expr) : MetaM (Option Expr) := do
  unless expression.isApp && expression.getAppFn.isConst do return none
  let some unfolded ← unfoldDefinition? expression | return none
  let unfolded := unfolded.headBeta
  unless unfolded.getAppFn.isConst do return none
  let originals := unfolded.getAppArgs
  let projections ← originals.mapM reduceProjection?
  unless projections.any Option.isSome do return none
  let mut args := #[]
  let mut type ← inferType unfolded.getAppFn
  let env ← getEnv
  for (arg, computed) in originals.zip projections do
    let .forallE _ domain body _ ← whnfD type | return none
    let arg ← if let some value := computed then pure value
      else if ← arg.getAppArgs.anyM (fun x => isProof x) then do
        let value ← whnfD arg
        let some name := value.getAppFn.constName? | pure arg
        let some (.ctorInfo info) := env.find? name | pure arg
        let expected ← whnfD domain
        if expected.isAppOf info.induct then
          let parameters := expected.getAppArgs.extract 0 info.numParams
          let fields := value.getAppArgs.extract info.numParams value.getAppNumArgs
          pure (mkAppN value.getAppFn (parameters ++ fields))
        else pure arg
      else pure arg
    args := args.push arg
    type := body.instantiate1 arg
  return some (mkAppN unfolded.getAppFn args)

/-- Supply defining equations at the sides of an observed data equality.
Retain the original assertion and add only checked equations as evidence. -/
def operationBridges (sources : Array Source) (selected : Std.HashSet Name) : MetaM (Array Source) := do
  unless vampire.projectionDefinitions.get (← getOptions) do return #[]
  let some goal := sources.find? (·.role == .negatedConjecture) | return #[]
  let .app (.const ``Not _) target := goal.statement.headBeta.consumeMData | return #[]
  let some (_, lhs, rhs) := target.eq? | return #[]
  unless lhs.isApp || rhs.isApp do return #[]
  let budget ← Export.SearchBudget.create 384
  let bridges ← budget.run do
    let mut facts := #[]
    for (side, index) in #[lhs, rhs].zipIdx do
      let some value ← operationValue? side | continue
      let head := value.getAppFn.constName!
      unless sources.any (fun source => source.role == .axiom && selected.contains source.name &&
          (source.statement.find? (·.isConstOf head)).isSome) do continue
      unless ← withoutModifyingState (isDefEq side value) do continue
      let statement ← mkEq side value
      let proof ← mkExpectedTypeHint (← mkEqRefl side) statement
      facts := facts.push ({
        name := (`subtype_operation).appendIndexAfter index
        statement := statement
        proof? := some proof } : Source)
    return facts
  return bridges.getD #[]

end VampireHammer.IR.SubtypeProjection
