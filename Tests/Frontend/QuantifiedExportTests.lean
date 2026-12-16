import VampireHammer
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.SuccPred.CompleteLinearOrder

/-! Fixed-premise exports that need a curried relation or a predicate at
the goal's index type. The index type can be empty in all examples. -/

open Lean Meta VampireHammer

namespace QuantifiedExportTests

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.timeLimit 5
set_option maxHeartbeats 4000000

private def hint (name : Name) : MetaM Premise.Premise := do
  let info ← getConstInfo name
  return { proof := mkConst name (info.levelParams.map Level.param), statement := info.type
           levelParams := info.levelParams.toArray, origin := .hint name.toString }

-- The guard is in the local context but absent from the selected facts.
-- It must remain an antecedent. Each assertion uses only its own source.
run_meta do
  let target ← getConstInfo ``Order.IsSuccPrelimit.le_iSup_iff
  forallTelescope target.type fun xs goal => do
    let some h ← xs.findM? (fun x => do return (← inferType x).isAppOf ``Order.IsSuccPrelimit)
      | throwError "expected a prelimit hypothesis"
    let bound ← hint ``Order.IsSuccPrelimit.le_sSup_iff
    let range ← hint ``Set.exists_range_iff
    let facts ← Export.QuantifiedIff.collect #[bound, range] goal
    unless facts.size == 2 do throwError "expected two specialized equivalences"
    for spec in facts do
      let .ok actual := Kernel.check (← getEnv) (← getLCtx) spec.proof
        | throwError "invalid instance proof"
      unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) actual spec.statement do
        throwError "wrong instance type"
      if spec.proof.containsFVar h.fvarId! || spec.statement.containsFVar h.fvarId! then
        throwError "used an omitted hypothesis"
      let .forallE _ d b _ := spec.statement | throwError "lost binder"
      let .lam _ _ proof _ := spec.proof | throwError "expected an abstracted parameter"
      unless b.isAppOf ``Iff && proof.getAppFn.constName? == some
          (if d.isAppOf ``Order.IsSuccPrelimit then ``Order.IsSuccPrelimit.le_sSup_iff
           else ``Set.exists_range_iff) do
        throwError "lost the guard or used an unexpected proof source"
    unless (← Export.QuantifiedIff.collect #[bound] goal).isEmpty do
      throwError "specialized without a matching quantified premise"

-- The set and its lower-bound condition must be visible to Vampire.
example {α : Type*} {ι : Sort*} [CompleteLattice α] (f : ι → α) (a : α) :
    a ≤ iInf f ↔ ∀ i, a ≤ f i := by
  vampire only [le_isGLB_iff, Set.forall_mem_range, isGLB_iInf]

-- Keep the surrounding parameter when the same existential occurs under
-- a different number of binders. No witness of ι is available.
theorem prelimit {α : Type*} {ι : Sort*} [CompleteLinearOrder α] (f : ι → α) (x : α)
    (h : Order.IsSuccPrelimit x) : x ≤ iSup f ↔ ∀ a < x, ∃ i, a ≤ f i := by
  vampire only [h, Order.IsSuccPrelimit.le_sSup_iff, Set.exists_range_iff]

-- Both LiftFun layers must expose their order relations.
theorem prodMono {G N : Type*} [Group G] [Group N] (H : Subgroup N) :
    Monotone fun K : Subgroup G => K.prod H := by
  vampire only [Subgroup.prod_mono, le_refl]

-- Check the accepted terms, including a polymorphic search replayed on
-- a ground problem. Referencing such a theorem alone is a direct proof.
run_meta do
  for (name, mode) in #[(``prelimit, "ho"), (``prodMono, "fo")] do
    let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
    unless VampireHammer.Replay.reconstructionModes info.value == #[mode] do
      throwError "unexpected replay dialect for {name}"
    let ref := mkConst name (info.levelParams.map Level.param)
    unless (VampireHammer.Replay.reconstructionModes ref).isEmpty do
      throwError "mistook a reference to {name} for a new refutation"

end QuantifiedExportTests
