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

end ClauseFeedbackTests
