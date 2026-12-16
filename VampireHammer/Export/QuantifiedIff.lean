import VampireHammer.Premise
import VampireHammer.Export.SearchBudget

/-! Specialize selected equivalences at the two sides of a quantified goal.

The first-order encoding of `∀ p, ... ↔ ∀ i, p (f i)` quantifies over
predicate *values*. It need not contain a value for the predicate used in
the goal. Supply the actual function and predicate before lambda lifting.
Each assertion comes from one premise. Vampire still has to combine the
equivalences and establish their conditions.
-/

namespace VampireHammer.Export.QuantifiedIff

open Lean Meta Premise

private def binder? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData with
  | .forallE _ d b _ => some (d, b)
  | .app (.app (.const ``Exists _) d) (.lam _ _ b _) => some (d, b)
  | _ => none

/-- `?p (?f i)` is outside the higher-order pattern fragment. A single
application of the bound variable in the goal determines both arguments,
even when the application is on the left of an equality or comparison. -/
private def matchBinder (pattern target : Expr) : MetaM Bool := do
  unless pattern.isForall == target.isForall do return false
  let some (domain, .app (.mvar p) (.app (.mvar f) (.bvar 0))) := binder? pattern | return false
  let some (ty, body) := binder? target | return false
  unless ← isDefEq domain ty do return false
  withLocalDeclD `i ty fun i => do
    let body := body.instantiate1 i
    for arg in body.getAppArgs do
      let .app fn input := arg | continue
      unless input == i && !fn.containsFVar i.fvarId! do continue
      let range ← inferType arg
      if range.containsFVar i.fvarId! then continue
      let predicate ← withLocalDeclD `a range fun a => do
        mkLambdaFVars #[a] (body.replace fun e => if e == arg then some a else none)
      if predicate.containsFVar i.fvarId! then continue
      return (← isDefEq (mkMVar f) fn) && (← isDefEq (mkMVar p) predicate) &&
        (← isDefEq pattern target)
    return false

/-- Use the same guards in two bounded quantifiers, for example `a < x`
and `a ∈ Iio x`. No change to a guard that differs by more than reduction. -/
private def alignBinders (e view : Expr) (fuel : Nat) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  let .forallE n d b bi := e | return e
  let .forallE _ d' b' _ := view | return e
  unless ← isDefEq d d' do return e
  withLocalDecl n bi d' fun x => do
    mkForallFVars #[x] (← alignBinders (b.instantiate1 x) (b'.instantiate1 x) fuel)

/-- Preserve the goal's notation on the matched side. On the other side
expose a hidden quantifier such as membership in a set of lower bounds. -/
private def alignedType (type anchor view : Expr) (left : Bool) : MetaM Expr :=
  forallTelescope type fun xs body => do
    let some (lhs, rhs) := body.iff? | return type
    let other ← Core.betaReduce (if left then rhs else lhs)
    let reduced ← whnfD other
    let other ← if (binder? reduced).isSome then alignBinders reduced view 3 else pure other
    let other ← Sym.etaReduceAll other
    mkForallFVars xs (if left then mkIff anchor other else mkIff other anchor)

private def instance? (hint : Premise) (label : String) (anchor view : Expr)
    (left : Bool) : MetaM (Option Premise) := withoutModifyingState <| withNewMCtxDepth do
  let levels ← hint.levelParams.mapM fun _ => mkFreshLevelMVar
  let proof := hint.proof.instantiateLevelParamsArray hint.levelParams levels
  let type := hint.statement.instantiateLevelParamsArray hint.levelParams levels
  let (params, _, body) ← forallMetaTelescope type
  let some (lhs, rhs) := body.iff? | return none
  let side := if left then lhs else rhs
  if (binder? anchor).isSome then
    unless ← matchBinder side anchor do return none
  else
    unless side.getAppFn.isConst && side.getAppFn.constName? == anchor.getAppFn.constName? &&
        (← isDefEq side anchor) do return none
  -- Keep every unresolved argument, including proof obligations, quantified.
  let closed ← abstractMVars (mkAppN proof params) (levels := false)
  if closed.expr.hasMVar || closed.expr.hasSorry || closed.numMVars >= params.size then return none
  check closed.expr
  let type ← inferType closed.expr
  let statement ← alignedType type anchor view left
  if statement.sizeWithoutSharing > type.sizeWithoutSharing + 2048 then return none
  unless ← isDefEq type statement do return none
  return some { proof := closed.expr, statement, origin := .specialized label false }

/-- A predicate may contain an outer parameter, as in `∀ a < x, ∃ i, a ≤ f i`.
Generalize it in the exported rule. Never assume the outer guard. -/
private def underBinders? (hint : Premise) (label : String) (anchor view : Expr)
    (left : Bool) (fuel : Nat) : MetaM (Option Premise) := do
  if let some fact ← instance? hint label anchor view left then return some fact
  let fuel + 1 := fuel | return none
  let .forallE n d b bi := anchor | return none
  unless (binder? b).isSome do return none
  withLocalDecl n bi d fun x => do
    let some fact ← underBinders? hint label (b.instantiate1 x) view left fuel | return none
    unless fact.proof.containsFVar x.fvarId! || fact.statement.containsFVar x.fvarId! do
      return some fact
    let proof ← mkLambdaFVars #[x] fact.proof
    let statement ← mkForallFVars #[x] fact.statement
    return some {fact with proof, statement}

/-- The focused export can use an instance in place of its polymorphic
source. Leave the regular export untouched if no predicate was recovered. -/
def collect (premises : Array Premise) (target : Expr) : MetaM (Array Premise) := do
  let some (lhs, rhs) := target.iff? | return #[]
  if target.hasMVar then return #[]
  let sides := #[(lhs, rhs), (rhs, lhs)]
  let (quantified, plain) := sides.partition fun (side, _) => (binder? side).isSome
  if quantified.isEmpty then return #[]
  let hints := premises.filter fun h =>
    h.origin matches .hint _ && h.statement.isForall && h.statement.getForallBody.iff?.isSome
  if hints.isEmpty || hints.size > 8 then return #[]
  let budget ← SearchBudget.create 1200
  let mut result := #[]
  for group in #[quantified, plain] do
    for hint in hints do
      let .hint label := hint.origin | continue
      if result.any (·.origin == .specialized label false) then continue
      for (anchor, view) in group do
        for left in #[true, false] do
          let some (some fact) ← budget.run (underBinders? hint label anchor view left 3) | continue
          result := result.push fact
          break
        if result.any (·.origin == .specialized label false) then break
    if result.isEmpty then break
  return result

end VampireHammer.Export.QuantifiedIff
