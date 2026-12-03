import Lean

/-!
# Facts and small meta utilities

The fact type of premise collection and enrichment, with its derivation
labels, and a few meta-level helpers. These were taken from lean-auto
(Apache-2.0, https://github.com/leanprover-community/lean-auto), which this
package no longer depends on: `DTr`, `UMonoFact`, `Lemma` and their basic
operations (`Auto/Translation/Assumptions.lean`), `withMaxHeartbeats` and
`trySynthInhabited` (`Auto/Lib/MetaExtra.lean`), `prepReduceExpr` and
`unfoldProj` (`Auto/Translation/Reduction.lean`), and `Bool.ite'`
(`Auto/Lib/BoolExtra.lean`).
-/

namespace VampireHammer

open Lean Meta

/-- The derivation of a fact: a label, or a node over the derivations it
came from. -/
inductive DTr where
  | node : String → Array DTr → DTr
  | leaf : String → DTr
  deriving Inhabited, Hashable, BEq

partial def DTr.toString : DTr → String
  | .node s dtrs => s ++ " [" ++ String.intercalate ", " (dtrs.map DTr.toString).toList ++ "]"
  | .leaf s => s

instance : ToString DTr where
  toString := DTr.toString

/-- A fact without universe parameters of its own: a proof of `type`. -/
structure UMonoFact where
  proof : Expr
  type : Expr
  deriv : DTr
  deriving Inhabited, Hashable, BEq

/-- A fact, possibly universe-polymorphic in `params`. -/
structure Lemma extends UMonoFact where
  params : Array Name
  deriving Inhabited, Hashable, BEq

instance : ToMessageData Lemma where
  toMessageData lem := m!"⦗⦗ {lem.proof} : {lem.type} @@ {lem.params} ⦘⦘"

def Lemma.instantiateMVars (lem : Lemma) : MetaM Lemma := do
  return { lem with proof := ← Lean.instantiateMVars lem.proof, type := ← Lean.instantiateMVars lem.type }

/-- Instantiate the first `lvls.size` universe parameters. -/
def Lemma.instantiateLevelParamsArray (lem : Lemma) (lvls : Array Level) : Lemma :=
  ⟨⟨lem.proof.instantiateLevelParamsArray lem.params lvls,
    lem.type.instantiateLevelParamsArray lem.params lvls, lem.deriv⟩,
   lem.params.extract lvls.size lem.params.size⟩

/-- The fact stated by a constant. -/
def Lemma.ofConst (name : Name) (deriv : DTr) : CoreM Lemma := do
  let some decl := (← getEnv).find? name
    | throwError "Lemma.ofConst: unknown constant {name}"
  -- Fresh universe names, as for hints (`Premise.freshLevelNames`): the
  -- constant's own (`u_1`) can coincide with the declaration's, which
  -- monomorphization keeps fixed.
  let fresh := decl.levelParams.toArray.mapIdx fun i _ => Name.mkNum `_vampire_u i
  let levels := fresh.toList.map Level.param
  return ⟨⟨.const name levels, decl.type.instantiateLevelParams decl.levelParams levels, deriv⟩, fresh⟩

/-- Run `x` with a heartbeat limit of `n` thousand, counted from now. -/
def withMaxHeartbeats [Monad m] [MonadLiftT BaseIO m] [MonadWithReaderOf Core.Context m]
    (n : Nat) (x : m α) : m α := do
  let numHeartbeats ← IO.getNumHeartbeats
  withReader (fun s => { s with initHeartbeats := numHeartbeats, maxHeartbeats := n * 1000 }) x

/-- An element of the type `e`, from an instance of `e` itself, of
`Inhabited e` or of `Nonempty e`. -/
def trySynthInhabited (e : Expr) : MetaM (Option Expr) := do
  let .sort lvl ← whnf (← instantiateMVars (← inferType e))
    | throwError "trySynthInhabited: {e} is not a type"
  let synth (e : Expr) : MetaM (Option Expr) := do
    if let some inh ← (try synthInstance? e catch _ => pure none) then return some inh
    if let some inh ← synthInstance? (mkApp (.const ``Inhabited [lvl]) e) then
      return some (mkApp2 (.const ``Inhabited.default [lvl]) e inh)
    if let some inh ← synthInstance? (mkApp (.const ``Nonempty [lvl]) e) then
      return some (mkApp2 (.const ``Classical.choice [lvl]) e inh)
    return none
  try
    if let some value ← synth e then return some value
    -- Instances indexed by two equal types (`Equiv.refl` for `α ≃ α`) do not
    -- apply when the types are only definitionally equal (`(ℝ → Prop) ≃ Set ℝ`):
    -- retry with one type argument replaced by the other.
    let args := e.getAppArgs
    if args.size > 4 then return none
    for j in [:args.size] do
      for i in [:j] do
        unless (← isType args[i]!) && (← isType args[j]!) do continue
        unless ← withNewMCtxDepth (isDefEq args[i]! args[j]!) do continue
        let variant := mkAppN e.getAppFn (args.set! j args[i]!)
        if let some value ← synth variant then
          if ← isDefEq (← inferType value) e then return some (← mkExpectedTypeHint value e)
    return none
  catch _ => return none

/-- A primitive projection `s.i` as an application of the projection function,
with the structure parameters read off the type of `s`. -/
def unfoldProj (e : Expr) : MetaM Expr :=
  match e with
  | .proj name idx struct => do
    let some (.inductInfo indi) := (← getEnv).find? name
      | throwError "unfoldProj: {name} is not an inductive type"
    let some structInfo := getStructureInfo? (← getEnv) name
      | throwError "unfoldProj: {name} is not a structure"
    let some projection := structInfo.getProjFn? idx
      | throwError "unfoldProj: projection index out of bounds"
    let type ← whnf (← inferType struct)
    let parameters := type.getAppArgs
    unless type.getAppFn.isConstOf name && parameters.size == indi.numParams do
      throwError "unfoldProj: unexpected structure type {type}"
    mkAppOptM projection ((parameters.map some).push (some struct))
  | _ => return e

/-- An application of a class's projection (`LT.lt`, `HAdd.hAdd`, `Min.min`)
to at least its instance argument. -/
def isClassOperation (e : Expr) : MetaM Bool := do
  let .const name _ := e.getAppFn | return false
  let some info ← getProjectionFnInfo? name | return false
  return info.fromClass && e.getAppNumArgs > info.numParams

/-- Reduce every subterm to weak head normal form at reducible transparency,
then turn primitive projections into projection functions.
Class operations stay folded (`isClassOperation`). -/
def prepReduceExpr (term : Expr) : MetaM Expr := do
  -- Class operations stay folded, as in `Premise.normalize`.
  let term ← withTransparency .reducible <| Meta.transform term
    (pre := fun e => do
      let e := e.consumeMData
      if ← isClassOperation e then return .continue e
      return .continue (← whnf e)) (usedLetOnly := false)
  Meta.transform term (pre := fun e => return .continue (← unfoldProj e))

/-- A fact with its statement reduced (`prepReduceExpr`) and beta-reduced. -/
def Lemma.preprocess (lem : Lemma) : MetaM Lemma := do
  let type ← prepReduceExpr (← Lean.instantiateMVars lem.type)
  return { lem with type := ← Core.betaReduce (← Lean.instantiateMVars type) }

/-- A conditional without the dependent `Decidable` instance: the local
conditional of replay. -/
noncomputable def Bool.ite' {α : Sort u} (p : Prop) (x y : α) : α :=
  @ite α p (Classical.propDecidable p) x y

theorem Bool.ite_simp.{u} : @ite = fun (α : Sort u) p _ => @Bool.ite' α p := by
  funext α p h x y
  unfold Bool.ite'
  congr

theorem Bool.ite'_eq_true {α : Sort u} (p : Prop) (a b : α) : p → Bool.ite' p a b = a := by
  intro hp; unfold Bool.ite'; exact ite_eq_left hp

theorem Bool.ite'_eq_false {α : Sort u} (p : Prop) (a b : α) : ¬ p → Bool.ite' p a b = b := by
  intro hp; unfold Bool.ite'; exact ite_eq_right hp

attribute [irreducible] Bool.ite'

end VampireHammer
