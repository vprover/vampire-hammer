import VampireHammer
import VampireHammer.IR.TargetedEnrichment

open Lean Meta Elab Tactic VampireHammer.IR

namespace TargetedEnrichmentTests

private axiom p : (n : Nat) → Fin n → Prop
private axiom q : (n : Nat) → Fin n → Prop
private axiom x : Fin 1
private axiom h : p 1 x
private axiom bridge (n : Nat) (y : Fin n) : p n y → q n y
private axiom unrelated : True

private def source (name : Name) : MetaM Source := do
  return { name, statement := (← getConstInfo name).type, proof? := some (mkConst name) }

run_meta do
  let bridge ← source ``bridge
  let h ← source ``h
  let irrelevant ← source ``unrelated
  let goal := mkNot (mkApp2 (mkConst ``q) (mkNatLit 1) (mkConst ``x))
  let first ← translate #[bridge, h, irrelevant, { name := `goal, statement := goal, role := .negatedConjecture }]
  let rejected := first.rejected.foldl (fun names (name, _) => names.insert name) {}
  let extras ← TargetedEnrichment.collect first.problem #[bridge, irrelevant] rejected []
  let expected ← inferType (mkApp (mkConst ``bridge) (mkNatLit 1))
  let ground ← inferType (mkApp2 (mkConst ``bridge) (mkNatLit 1) (mkConst ``x))
  unless ← extras.anyM (fun candidate => do
      return candidate.name.toString.contains "_targeted_".toSlice &&
        ((← isDefEq candidate.statement expected) || (← isDefEq candidate.statement ground))) do
    throwError "expected the selected premise specialized at the observed `Fin 1`"
  for extra in extras do
    let some proof := extra.proof? | throwError "missing checked premise proof"
    unless ← isDefEq (← inferType proof) extra.statement do throwError "invalid checked premise proof"
  unless (← TargetedEnrichment.collect first.problem #[irrelevant] rejected []).isEmpty do
    throwError "targeted enrichment used an unselected premise"
  let disabled ← withOptions (fun options =>
      (vampire.irDependentTypingGuards.set (vampire.irInstances.set
        (vampire.irAlignDefinitions.set options false) false) false)) <|
    TargetedEnrichment.collect first.problem #[bridge] rejected []
  unless disabled.isEmpty do
    throwError "targeted enrichment ignored the instance and alignment options"

private axiom marker : Prop
private class Required : Prop where
  evidence : marker

private axiom guardedBridge [Required] (n : Nat) (y : Fin n) : p n y → q n y

run_meta do
  let bridge ← source ``guardedBridge
  let h ← source ``h
  let first ← translate #[bridge, h]
  let rejected := first.rejected.foldl (fun names (name, _) => names.insert name) {}
  withLocalDecl `unselected .instImplicit (mkConst ``Required) fun unselected => do
    let collect := TargetedEnrichment.collect first.problem #[bridge] rejected []
    let unrestricted ← collect
    unless unrestricted.any (fun src => src.proof?.any (·.containsFVar unselected.fvarId!)) do
      throwError "expected the fixture to exercise synthesis from a local proof instance"
    let restricted ← withOptions (vampire.onlyFacts.set · true) collect
    unless !restricted.isEmpty &&
        restricted.all (fun src => src.proof?.all (!·.containsFVar unselected.fvarId!)) do
      throwError "targeted grounding consumed a proof instance outside the selected premises"

set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.timeLimit 2
set_option vampire.parallel false
set_option vampire.datatypes false
set_option vampire.use_portfolio false
set_option vampire.irStagedExportHeartbeats 1

private axiom result : Prop
private axiom conclude : q 1 x → result

private def checkTargetedReplay (action : TacticM Unit) (factSuffix : String) : TacticM Unit := do
  let saved ← getTraceState
  try
    withOptions (·.setBool `trace.vampire.routes true) action
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    unless messages.any (fun m => m.contains "focused targeted route/".toSlice &&
        m.contains "replayed successfully".toSlice) do
      throwError "expected the targeted focused proof to replay"
    unless messages.any (fun m => m.contains "focused targeted route added".toSlice &&
        m.contains factSuffix.toSlice) do
      throwError "expected the targeted proof problem to include {factSuffix}"
  finally
    setTraceState saved

elab "check_targeted " suffix:str " in " tactic:tacticSeq : tactic =>
  checkTargetedReplay (evalTactic tactic) suffix.getString

example : result := by
  fail_if_success vampire only [h, conclude]
  check_targeted "_targeted_" in
    vampire only [bridge, h, conclude]

example (B C : Nat → Type) (n : Nat) (k : B n → Nat) (flag : Prop)
    (p q : (x : B n) → C (k x) → Prop)
    (hp : ∀ x y, p x y) (step : ∀ x y, p x y → q x y) :
    flag ∨ ¬ (∃ x, ∃ y, ¬ q x y) := by
  check_targeted "typing_guard" in
    vampire only [hp, step]

end TargetedEnrichmentTests
