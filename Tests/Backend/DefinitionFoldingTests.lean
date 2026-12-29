import VampireHammer.Backend.Definitions

open Lean Meta Elab Tactic VampireHammer.Backend

-- Function definitions can be folded after CNF. Call the handler directly
-- so a fallback to grind cannot mask failure to unpack the first parent.
elab "fold_clause " source:ident : tactic => withMainContext do
  let h ← getFVarFromUserName source.getId
  let target ← inferType h
  let literals := some #[target.appFn!.appArg!, target.appArg!]
  let some proof ← Internal.toClauseForm h target 0 literals
    | throwError "could not encode test clause"
  let parent : ParentProof := {
    parent := { name := "clause" }, binders := #[], existentialVariables := #[]
    componentBinders := #[], target, proof, clauseForm := true, clauseLiterals? := literals
    cnfCandidates := pure none }
  let goal ← getMainGoal
  let some result ← definitionFolding {
    step := {
      name := "fold", binders := #[], parents := #[parent.parent]
      sourceFact? := none, inference? := none, clausePhase := true }
    target := ← goal.getType, clauseLiterals? := none, parents := #[parent]
    sourceProof? := none, sourceFVars := #[], symbols := {} }
    | throwError "definition folding failed"
  closeMainGoal `fold_clause result

example (P : Nat → Prop) (q : Prop) (f : Nat → Nat) (x : Nat) (h : q ∨ ¬P (f x)) :
    let y := f x
    q ∨ ¬P y := by
  intro y
  fold_clause h

example (P : Nat → Prop) (q : Prop) (f : Nat → Nat) (x : Nat) (_h : q ∨ ¬P (f x)) (hq : q) :
    let y := x
    q ∨ ¬P y := by
  intro y
  fail_if_success fold_clause _h
  exact Or.inl hq

-- A derived clause may already be in Holds form with equality reversed.
example (a b : Nat) (h : VampireHammer.Clause.Holds [a = b]) :
    VampireHammer.Clause.Holds [b = a] := by
  run_tac withMainContext do
    let h ← getFVarFromUserName `h
    let target ← mkEq (← getFVarFromUserName `b) (← getFVarFromUserName `a)
    let some proof ← Internal.toClauseForm h target 0 (some #[target])
      | throwError "could not reorient clause equality"
    closeMainGoal `reorient_clause proof
