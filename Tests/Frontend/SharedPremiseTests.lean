import VampireHammer
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Atoms
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Fixed-premise problems with a shared function parameter. Check both
the proof dependencies of the export and the external replay. -/

open Lean Meta VampireHammer

namespace SharedPremiseTests

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.onlyFacts true
set_option vampire.decomposeGoals false
set_option vampire.timeLimit 5
set_option maxHeartbeats 6000000

private def selected (name : Name) : MetaM Lemma :=
  Lemma.ofConst name (.leaf s!"❰{name}❱")

private def checkSource (fact : Lemma) : MetaM Unit := do
  let .ok actual := Kernel.check (← getEnv) (← getLCtx) fact.proof
    | throwError "invalid instance proof for {fact.type}"
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) actual fact.type do
    throwError "wrong instance type for {fact.type}"

-- None of the local proof hypotheses, including proposition-valued
-- instances, was selected. Each statement must keep all of its guards.
-- Test exact preservation before problem-wide rewriting of the statements.
set_option vampire.unfoldMode "grind" in
run_meta do
  forallTelescope (← getConstInfo ``mul_self_inj).type fun xs goal => do
    let plan : UnfoldingPlan.Plan := {}
    let inputs := #[← selected ``strictMonoOn_mul_self, ← selected ``StrictMonoOn.eq_iff_eq]
    let (_, facts) ← plan.specialize inputs goal
    let #[given, rule] := facts | throwError "expected two independent statements"
    for (fact, input) in facts.zip inputs do
      checkSource fact
      unless fact.proof.getLambdaBody.getAppFn.constName? == input.proof.constName? do
        throwError "unexpected proof source"
      for x in xs do
        if (← isProof x) && fact.proof.containsFVar x.fvarId! then
          throwError "used an omitted hypothesis"
    let .forallE _ pos (.forallE _ mono body _) _ := given.type
      | throwError "missing monotonicity hypotheses"
    let .forallE _ guard (.forallE _ _ (.forallE _ _ conclusion _) _) _ := rule.type
      | throwError "missing shared predicate or nonnegativity hypotheses"
    unless pos.isAppOf ``PosMulStrictMono && mono.isAppOf ``MulPosMono &&
        body.isAppOf ``StrictMonoOn && (← isDefEq guard body) && (← isDefEq conclusion goal) do
      throwError "unexpected specialization"
    let (_, wide) ← plan.sources inputs (mkNot goal) false
    unless inputs.all wide.contains do throwError "lost a general premise on the wide route"
    let (_, disabled) ← withOptions (·.setBool `vampire.irAlignDefinitions false) do
      plan.sources inputs (mkNot goal) true
    unless disabled == inputs do throwError "specialized with alignment disabled"
    let explicit := { plan with explicit := #[``StrictMonoOn] }
    unless (← explicit.specialize inputs goal).2 == inputs do
      throwError "overrode an explicit unfolding"

-- The same theorem can be specialized with a unique function-indexed
-- record. Two possible records must leave it polymorphic.
run_meta do
  forallTelescope (← getConstInfo ``GaloisInsertion.l_inf_u).type fun xs goal => do
    let some gi ← xs.findM? (fun x => do return (← inferType x).isAppOf ``GaloisInsertion)
      | throwError "missing insertion"
    let plan : UnfoldingPlan.Plan := {}
    let law ← selected ``GaloisInsertion.gc
    let (_, #[fact]) ← plan.specialize #[law] goal | throwError "missing supplied law"
    checkSource fact
    unless fact.proof.containsFVar gi.fvarId! do throwError "missing local record"
    withLocalDeclD `another (← inferType gi) fun _ => do
      unless (← plan.specialize #[law] goal).2 == #[law] do
        throwError "selected one of two possible records"

-- Use the statements of existing theorems while supplying just the
-- historical proof dependencies. No reference to the target is supplied.
theorem ball : type_of% @Metric.nhds_basis_ball := by
  intros
  vampire only [*, Metric.uniformity_basis_dist, nhds_basis_uniformity]

-- A goal instance of `mem_iff` already exists before the source pass.
-- It must still be able to constrain each of the other two hints.
theorem membership : type_of% @Filter.mem_nhds_iff := by
  intros
  run_tac do
    let saved ← getTraceState
    try
      withOptions (·.setBool `trace.vampire.routes true) do
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          vampire only [*, Filter.HasBasis.mem_iff, Filter.HasBasis.nhds, Filter.basis_sets]))
      let messages ← (← getTraces).toArray.mapM (·.msg.toString)
      let focused := messages.filter (·.contains "focused route/".toSlice)
      unless focused.any (·.contains "received 4 assertions".toSlice) &&
          focused.any (·.contains "replayed successfully".toSlice) do
        throwError "expected the negated goal and three supplied statements"
    finally
      setTraceState saved

set_option vampire.irStagedExportHeartbeats 1 in
theorem cauchy : type_of% @EMetric.cauchySeq_iff := by
  intros
  vampire only [*, Filter.HasBasis.cauchySeq_iff, uniformity_basis_edist]

theorem square : type_of% @mul_self_inj := by
  intros
  vampire only [*, StrictMonoOn.eq_iff_eq, strictMonoOn_mul_self]

-- A local antitonicity predicate fixes the function in the supplied
-- duality law. The order used by the comparison must be the dual one.
theorem reverseComparison : type_of% @StrictAntiOn.cmp_map_eq := by
  intros
  vampire only [*, StrictMonoOn.cmp_map_eq, StrictAntiOn.dual_right]

theorem connection : type_of% @GaloisInsertion.l_inf_u := by
  intros
  vampire only [*, GaloisConnection.u_inf, GaloisInsertion.gc, GaloisInsertion.l_u_eq]

theorem atom : type_of% @GaloisInsertion.isAtom_iff' := by
  intros
  vampire only [*, GaloisInsertion.isAtom_iff, GaloisInsertion.l_u_eq]

theorem columns : type_of% @Matrix.ext_of_mulVec_single := by
  intros
  vampire only [*, Matrix.ext, Matrix.mulVec_single_one]

theorem rows : type_of% @Matrix.ext_of_single_vecMul := by
  intros
  vampire only [*, Matrix.ext, Matrix.single_one_vecMul]

run_meta do
  for name in #[``ball, ``membership, ``cauchy, ``square, ``reverseComparison,
      ``connection, ``atom, ``columns, ``rows] do
    let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
    if info.value.hasSorry || (VampireHammer.Replay.reconstructionModes info.value).isEmpty then
      throwError "missing Vampire replay for {name}"

end SharedPremiseTests
