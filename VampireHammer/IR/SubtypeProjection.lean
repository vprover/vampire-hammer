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

end VampireHammer.IR.SubtypeProjection
