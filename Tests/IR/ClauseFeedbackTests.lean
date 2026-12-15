import VampireHammer

open Lean Meta VampireHammer VampireHammer.IR VampireHammer.IR.ClauseFeedback

namespace ClauseFeedbackTests

#guard parse? "% VH_CLAUSE 200 c1_f\n" == none
#guard parse? "% VH_FEEDBACK 2\n% VH_CLAUSE 200 c1_f\n" == none
#guard parse? "% VH_FEEDBACK 1\n% SZS status Timeout\n% VH_CLAUSE 201 ignored" == some #[]
#guard parse? ("% VH_FEEDBACK 1\n% VH_CLAUSE 201 c1_f\n% VH_CLAUSE 201 c1_f\n" ++
  "% VH_CLAUSE 0 c2_g\n% VH_CLAUSE x c2_g\n% VH_CLAUSE 999 c2_g\n" ++
  "% VH_CLAUSE 200 " ++ String.ofList (List.replicate 384 'x') ++ "\n") ==
    some #[⟨201, "c1_f"⟩]
#guard (parse? ("% VH_FEEDBACK 1\n" ++ String.join
  ((List.range 10).map fun i => s!"% VH_CLAUSE 100 c{i}_f\n"))).map Array.size == some 8

#guard parseRanked? "% VH_FEEDBACK 1\n% VH_CLAUSE 200 c1_f" == none
#guard parseRanked? ("% VH_FEEDBACK 2\n% VH_PRODUCTIVE 125 c1_f\n% VH_UNRESOLVED 212 c2_g\n" ++
  "% VH_PRODUCTIVE 125 c1_f\n% VH_UNRESOLVED 0 bad\n% VH_PRODUCTIVE 301 bad\n" ++
  "% SZS status Timeout\n% VH_UNRESOLVED 200 ignored") ==
    some ⟨#[⟨125, "c1_f"⟩], #[⟨212, "c2_g"⟩]⟩
#guard (parseRanked? ("% VH_FEEDBACK 2\n" ++ String.join ((List.range 12).map fun i =>
  s!"% VH_UNRESOLVED 200 c{i}_f\n% VH_PRODUCTIVE 100 c{i}_g\n"))).map
    (fun s => (s.productive.size, s.unresolved.size)) == some (8, 8)

-- A model favors outstanding obligations. A timeout or give-up uses both
-- rankings equally, even when their raw scores are on very different scales.
run_meta do
  let productive : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert `used 100 |>.insert `both 50
  let unresolved : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert `openGoal 270 |>.insert `both 135
  let model := blend true productive unresolved
  let timeout := blend false productive unresolved
  unless model[`openGoal]? == some 900 && model[`used]? == some 300 && model[`both]? == some 600 &&
      timeout[`openGoal]? == some 300 && timeout[`used]? == some 300 && timeout[`both]? == some 300 do
    throwError "incorrect termination-aware ranking"
  unless (blend true productive {})[`used]? == some 300 && (blend false {} unresolved)[`openGoal]? == some 300 do
    throwError "single-ranking fallback failed"

-- The portfolio decodes separate options inside each worker.
#guard !(replayArguments {} .tf0).contains "--unused_predicate_definition_removal"
#guard (replayArguments {} .tf0 (feedback := true)).any
  (fun arg => arg.contains ":unused_predicate_definition_removal=off:selection=0:avatar=off".toSlice)
#guard (replayArguments (vampire.use_portfolio.set {} false) .tf0 (feedback := true)).contains "--avatar"

private axiom seed : Nat → Prop
private axiom link : Nat → Prop
private axiom goal : Nat → Prop
private axiom extra : Nat → Prop
private axiom foundation : ∀ x, seed x → link x
private axiom stepFact : ∀ x, link x → goal x
private axiom startFact : seed 0
private theorem bridge : ∀ x, seed x → link x := foundation
private theorem aliasBridge : ∀ x, seed x → link x := bridge
private theorem transitiveAlias : ∀ x, seed x → link x := aliasBridge
private theorem irrelevant (x : Nat) (h : extra x) : extra x := h
private theorem weak (x : Nat) (h : link x) (_ : extra x) : link x := h

run_meta do
  let available := SuggestedLemmas.availableBefore (← getEnv) (some ``bridge)
  if available ``bridge || available ``aliasBridge || available ``transitiveAlias ||
      !available ``irrelevant then
    throwError "target dependency check failed"
  let translation ← translate #[
    { name := `step, statement := ← inferType (mkConst ``stepFact), proof? := some (mkConst ``stepFact) },
    { name := `start, statement := ← inferType (mkConst ``startFact), proof? := some (mkConst ``startFact) }]
  let (problem, output) ← renderProblem translation.problem
  let some token := output.symbols.findSome? (fun (t, id, _) => do
      let interp ← (← problem.sig.consts[id]?).interp
      guard (interp.value.isConstOf ``link)
      return t)
    | throwError "link was missing from the symbol table"
  let some filter := symbolFilter? problem output | throwError "no lookup keys"
  unless (filter.splitOn " ").contains token do throwError "the sampler would miss link"
  let block := s!"% VH_FEEDBACK 2\n% VH_UNRESOLVED 211 ~{token}(X)\n% VH_PRODUCTIVE 201 fake"
  let sample := evidence problem output block true true
  unless sample.clues == 2 && sample.productive == 1 && sample.unresolved == 1 &&
      sample.protocol == 2 && sample.weights.size == 1 && sample.weights[``link]? == some 900 do
    throwError "unexpected model evidence"
  if (evidence problem output block false true).protocol ≠ 0 then
    throwError "mixed feedback protocols"
  let unknown := #[⟨299, s!"~skolem({token}_other,spoof_{token},$$fake,bridge)"⟩, ⟨140, "link"⟩]
  unless (symbols problem output unknown).isEmpty do throwError "trusted a partial or unexported name"
  let clues := unknown ++ #[⟨290, s!"~{token}(X0)"⟩, ⟨110, s!"{token}(X0)"⟩]
  let weights := symbols problem output clues
  unless weights.size == 1 && weights[``link]? == some 290 do throwError "lost strongest clue"
  let selected ← ClauseFeedback.select problem weights (some ``aliasBridge) 1
  let some found := selected[0]? | throwError "omitted bridge theorem"
  unless selected.size == 1 && found.proof.getUsedConstants.contains ``bridge do
    throwError "expected the available theorem connecting the clue to the existing premise"
  unless ← isDefEq found.type (← inferType found.proof) do throwError "invalid proof"
  unless (← ClauseFeedback.select problem weights none 0).isEmpty do throwError "ignored limit"
  let several ← ClauseFeedback.select problem weights (some ``aliasBridge) 8
  unless several.size == 2 && several.any (·.proof.getUsedConstants.contains ``weak) do
    throwError "expected two distinct, relevant theorem statements"
  let extended ← translate #[
    { name := `step, statement := ← inferType (mkConst ``stepFact), proof? := some (mkConst ``stepFact) },
    { name := `supplied, statement := ← inferType (mkConst ``bridge), proof? := some (mkConst ``bridge) }]
  let (problem, output) ← renderProblem extended.problem
  let some token := output.symbols.findSome? (fun (t, id, _) => do
      let interp ← (← problem.sig.consts[id]?).interp
      guard (interp.value.isConstOf ``link)
      return t)
    | throwError "missing link in extended export"
  let more ← ClauseFeedback.select problem (symbols problem output #[⟨290, token⟩]) none 8
  if more.any (fun lemma => lemma.proof.getUsedConstants.contains ``bridge) then
    throwError "selected a supplied theorem twice"
  -- Populate more than 32 distinct relevant theorem statements.
  for i in [:36] do
    let value := mkApp (mkConst ``foundation) (mkNatLit i)
    addDecl <| .thmDecl {
      name := `ClauseFeedbackTests.limit ++ Name.mkSimple s!"lemma{i}"
      levelParams := []
      type := ← inferType value
      value }
  for limit in #[8, 32, 100] do
    unless (← ClauseFeedback.select problem weights none limit).size == min limit 32 do
      throwError "failed to honor feedback lemma limit {limit}"

end ClauseFeedbackTests
