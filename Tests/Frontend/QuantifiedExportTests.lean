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

private def nextIndex (x : Nat) := x + 1
private def pullback (s : Set Nat) := nextIndex ⁻¹' s
private theorem nextIndex_eq (x : Nat) : nextIndex x = x + 1 := rfl
private theorem pullback_rule (s : Set Nat) (x : Nat) : x ∈ pullback s ↔ nextIndex x ∈ s := Iff.rfl
private theorem testGoal (s : Set Nat) (x : Nat) : x ∈ pullback s ↔ x ∈ pullback s := Iff.rfl

run_meta do
  let asLemma (n : Name) : MetaM Lemma := do
    let h ← hint n
    return ⟨⟨h.proof, h.statement, .leaf "selected"⟩, h.levelParams⟩
  let rule ← asLemma ``nextIndex_eq
  let keep ← asLemma ``pullback_rule
  forallTelescope (← getConstInfo ``testGoal).type fun _ goal => do
    unless (← UnfoldingPlan.linkedWrapper? goal #[rule]) == some ``pullback do
      throwError "failed to expose the selected map"
    if (← UnfoldingPlan.linkedWrapper? goal #[rule, keep]).isSome then
      throwError "unfolded a set with its own membership rule"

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
-- Exercise the higher-order route with the surrounding definitions folded.
set_option vampire.unfoldMode "grind" in
theorem prelimit {α : Type*} {ι : Sort*} [CompleteLinearOrder α] (f : ι → α) (x : α)
    (h : Order.IsSuccPrelimit x) : x ≤ iSup f ↔ ∀ a < x, ∃ i, a ≤ f i := by
  vampire only [h, Order.IsSuccPrelimit.le_sSup_iff, Set.exists_range_iff]

open Lean.Elab.Tactic

-- A later successful wide proof would conceal the disconnected first
-- export. Check the actual route on which the refutation replayed.
private def checkOrderExport (route : String) (action : TacticM Unit)
    (expected := "application of Relator.LiftFun") : TacticM Unit := do
  let saved ← getTraceState
  try
    withOptions (·.setBool `trace.vampire.routes true) action
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    unless messages.any (fun m => m.contains route.toSlice && m.contains "replayed successfully".toSlice) do
      throwError "expected replay on {route}"
    unless messages.any (fun m => m.contains route.toSlice && m.contains expected.toSlice) do
      throwError "missing {expected} on {route}"
    if messages.any (fun m => m.contains route.toSlice &&
        (m.contains "field_equation".toSlice || m.contains "Satisfiable".toSlice)) then
      throwError "the order goal should close without expanding the order field"
  finally
    setTraceState saved

-- The goal and the polymorphic lemma reach the same order through
-- different projections of the complete lattice. The reduced export
-- must retain their checked equality without expanding the lattice.
set_option vampire.irStagedExportHeartbeats 1 in
set_option vampire.unfoldMode "grind" in
theorem infStaged {α : Type*} {ι : Sort*} [CompleteLattice α] (f : ι → α) (a : α) :
    a ≤ iInf f ↔ ∀ i, a ≤ f i := by
  run_tac do
    checkOrderExport "focused base route/" (evalTactic (← `(tactic|
      vampire only [le_isGLB_iff, Set.forall_mem_range, isGLB_iInf]))) "instance_eq_"

-- Both LiftFun layers must expose their order relations. The goal stops
-- at the comparison which that rule concludes.
theorem prodMono {G N : Type*} [Group G] [Group N] (H : Subgroup N) :
    Monotone fun K : Subgroup G => K.prod H := by
  run_tac do
    checkOrderExport "focused route/" (evalTactic (← `(tactic| vampire only [Subgroup.prod_mono, le_refl])))

-- Force the checkpoint before any rich preprocessing can complete.
set_option vampire.irStagedExportHeartbeats 1 in
theorem prodMonoStaged {G N : Type*} [Group G] [Group N] (H : Subgroup N) :
    Monotone fun K : Subgroup G => K.prod H := by
  run_tac do
    checkOrderExport "focused base route/" (evalTactic (← `(tactic| vampire only [Subgroup.prod_mono, le_refl])))

-- A local copy has no outer type binders. An explicitly opened copy
-- already has the implication form when it reaches the source pass.
set_option vampire.irStagedExportHeartbeats 1 in
example {G N : Type*} [Group G] [Group N] (H : Subgroup N) :
    Monotone fun K : Subgroup G => K.prod H := by
  have law := @Subgroup.prod_mono G _ N _
  run_tac do
    checkOrderExport "focused base route/" (evalTactic (← `(tactic| vampire only [*, le_refl])))

set_option vampire.irStagedExportHeartbeats 1 in
example {G N : Type*} [Group G] [Group N] (H : Subgroup N) :
    Monotone fun K : Subgroup G => K.prod H := by
  run_tac do
    checkOrderExport "focused base route/" (evalTactic (← `(tactic|
      vampire only [Subgroup.prod_mono, le_refl] (unfold := [Relator.LiftFun]))))

set_option vampire.unfoldMode "plan" in
theorem prodMonoPlan {G N : Type*} [Group G] [Group N] (K : Subgroup G) :
    Monotone fun H : Subgroup N => K.prod H := by
  run_tac do
    checkOrderExport "focused route/" (evalTactic (← `(tactic| vampire only [Subgroup.prod_mono, le_refl])))

-- Check the accepted terms, including a polymorphic search replayed on
-- a ground problem. Referencing such a theorem alone is a direct proof.
run_meta do
  for (name, mode) in #[(``prelimit, "ho"), (``infStaged, "ho"), (``prodMono, "fo"),
      (``prodMonoStaged, "fo"), (``prodMonoPlan, "fo")] do
    let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
    unless VampireHammer.Replay.reconstructionModes info.value == #[mode] do
      throwError "unexpected replay dialect for {name}"
    let ref := mkConst name (info.levelParams.map Level.param)
    unless (VampireHammer.Replay.reconstructionModes ref).isEmpty do
      throwError "mistook a reference to {name} for a new refutation"

end QuantifiedExportTests
