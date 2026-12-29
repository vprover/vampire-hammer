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

private def block (row : String) : String :=
  "% SZS output start Saturation.\n" ++ row ++ "\n% SZS output end Saturation.\n"

private def goalRow := "cnf(u25,negated_conjecture,\n    ~c1_link(c2_x))."
#guard (Saturation.goalTokens (block goalRow)).contains "c1_link"
#guard (Saturation.goalTokens (block "cnf(u3,negated_conjecture,~c1_link(c2_x)).")).size == 2
#guard (Saturation.goalTokens ("% SZS output start Saturation.\n" ++ goalRow)).isEmpty
#guard (Saturation.goalTokens (goalRow ++ block "cnf(u2,axiom,\n  c1_link(c2_x)).")).isEmpty
#guard (Saturation.goalTokens (block "cnf(u1,negated_conjecture,~c1 | a | b | c | d).")).isEmpty
#guard (Saturation.goalTokens (block "cnf(u1,negated_conjecture,\ncnf(u2,axiom,c1_x).")).isEmpty
#guard (Saturation.goalTokens (block (goalRow ++ "\n" ++ String.ofList (List.replicate 65536 'x')))).isEmpty

private structure Rule (α : Type) where
  valid : α → Prop

private opaque linked : α → α → Prop
private def near (r : Rule α) : Rule α := ⟨fun x => ∃ y, r.valid y ∧ linked x y⟩
private def feasible (r : Rule α) (x : α) : Prop := (near r).valid x

-- An exact printed token selects a checked application. Neither an unknown
-- identifier nor text resembling a Lean theorem supplies a premise.
run_meta do
  withLocalDeclD `r (mkApp (mkConst ``Rule) (mkConst ``Nat)) fun r => do
    let lhs ← mkAppM ``feasible #[r, mkNatLit 0]
    let base ← translate #[{ name := `goal, statement := mkNot lhs, role := .negatedConjecture }]
    let (problem, output) ← renderProblem base.problem
    let some token := output.symbols.findSome? (fun (t, id, _) => do
      let interp ← (← problem.sig.consts[id]?).interp
      guard (interp.value.getAppFn.isConstOf ``feasible)
      return t) | throwError "expected the folded predicate"
    let collect (word : String) := TargetedEnrichment.collect problem #[] {} []
      (some (output, block s!"cnf(u1,negated_conjecture,~{word}(sK1))."))
    let #[fact] ← collect token | throwError "missing checked reduction"
    let some proof := fact.proof? | throwError "missing equivalence proof"
    check proof
    unless fact.statement.iff?.any (fun (a, b) => a == lhs && b.isAppOf ``Exists) &&
        (← isDefEq (← inferType proof) fact.statement) do
      throwError "unexpected reduction {fact.statement}"
    for word in #[s!"{token}_extra", s!"spoof_{token}", "sK1", "feasible"] do
      unless (← collect word).isEmpty do throwError "trusted {word}"
    for option in [`vampire.irAlignDefinitions, `vampire.irDefinitionEquations, `vampire.irSaturationRefinement] do
      unless (← withOptions (·.setBool option false) (collect token)).isEmpty do
        throwError "ignored {option}"

-- Keep the projection folded until the model-guided retry.
set_option vampire.unfoldMode "grind"
set_option vampire.irStagedExportHeartbeats 3000
set_option vampire.decomposeGoals false

-- The first equation stops at the record projection. The model still
-- contains the predicate, so expose the existential and let Vampire find y.
example (r : Rule α) (x y : α) (hy : r.valid y) (hs : linked x y) : feasible r x := by
  check_targeted "saturation_equation" in
    vampire only [hy, hs]

private def differs (a : α) : Rule α := ⟨fun x => a ≠ x⟩
private opaque accepts : α → α → Prop

-- Here the first of two guards of the selected rule needs the equation.
example (x y : α) (p : Prop) (hp : p) (h : (differs x).valid y → p → accepts x y)
    (hrefl : ∀ a : α, accepts a a) : accepts x y := by
  fail_if_success vampire only [h, hrefl]
  check_targeted "saturation_equation" in
    vampire only [h, hp, hrefl]

private structure Cell (α : Type) where
  contents : α
private opaque next : α → α := id
private def pack (x : α) : Cell α := ⟨next x⟩
private def readCell (x : α) : α := (pack x).contents

-- A model can rewrite the projection away while retaining y on the
-- other side. The checked reduction must originate in the Lean goal.
example (x y : α) (h : next x = y) : readCell x = y := by
  check_targeted "saturation_equation" in
    vampire only [h]

end TargetedEnrichmentTests
