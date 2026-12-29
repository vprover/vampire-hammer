import VampireHammer.Backend.HigherOrder

open Lean Meta Elab Tactic
open VampireHammer.Backend VampireHammer.Backend.Internal

private def lookup (name : String) : MetaM Expr := do
  for declaration in ← getLCtx do
    if declaration.userName.toString == name then return declaration.toExpr
  throwError "missing local {name}"

private partial def literals : Expr → Array Expr
  | .app (.app (.const ``Or _) left) right => literals left ++ literals right
  | body => #[body]

private def clauseLiterals (type : Expr) (count : Nat) : MetaM (Array Expr) := do
  let mut body := type
  for _ in [:count] do
    body ← whnf body
    unless body.isForall do throwError "missing clause binder"
    body := body.bindingBody!
  pure (literals body)

private def clauseInput (proof target : Expr) (before after : Array String) : MetaM RuleInput := do
  let parentType ← inferType proof
  let source ← clauseLiterals parentType before.size
  let targetLiterals ← clauseLiterals target after.size
  let some proof ← toClauseForm proof parentType before.size (some source) false #[]
    | throwError "source clause conversion failed"
  pure {
    step := {
      name := "ho"
      binders := after.map fun name => { name }
      parents := #[{ name := "parent" }]
      sourceFact? := none
      inference? := none
      clausePhase := false }
    target
    clauseLiterals? := some targetLiterals
    parents := #[{
      parent := { name := "parent" }
      binders := before.map fun name => { name }
      existentialVariables := #[]
      componentBinders := #[]
      target := parentType
      clauseForm := true
      clauseLiterals? := some source
      cnfCandidates := pure none
      proof }]
    sourceProof? := none
    sourceFVars := #[]
    symbols := {} }

private def replayEquality (rule : String) (before after : Array String) : TacticM Unit :=
  withMainContext do
    let goal ← getMainGoal
    let target ← goal.getType
    let input ← clauseInput (← lookup "h") target before after
    let some stored ← higherOrderEquality input rule | throwError "clause equality rule declined"
    let some proof ← fromClauseForm stored target after.size input.clauseLiterals?
      | throwError "result clause conversion failed"
    unless ← isTypeCorrect proof do throwError "invalid equality inference"
    goal.assign proof

theorem argument_congruence_clause (A : Prop) (f g : Nat → Nat) (h : A ∨ f = g) :
    ∀ x, A ∨ f x = g x := by
  run_tac replayEquality "argument_congruence" #[] #["X"]

theorem argument_congruence_curried (A : Prop) (f g : Nat → Nat → Nat) (h : f = g ∨ A) :
    ∀ x y, f x y = g x y ∨ A := by
  run_tac replayEquality "argument_congruence" #[] #["X", "Y"]

-- The new argument appears before the retained one after beta reduction.
-- It cannot be recovered by peeling the last argument from each side.
theorem argument_congruence_lambda (A : Nat → Prop) (f g : Bool → Nat → Nat)
    (h : ∀ j, (fun i => f i j) = (fun i => g i j) ∨ A j) :
    ∀ j i, f i j = g i j ∨ A j := by
  run_tac replayEquality "argument_congruence" #["J"] #["J", "I"]

example (A : Nat → Prop) (f g : Bool → Nat → Nat)
    (h : ∀ j, (fun i => f i j) = (fun i => g i j) ∨ A j) :
    ∀ j i, g i j = f i j ∨ A j := by
  run_tac replayEquality "argument_congruence" #["J"] #["J", "I"]

example (f g : Bool → Nat → Nat)
    (h : ∀ j, (fun i => f i j) = (fun i => g i j)) :
    ∀ i j, f i j = g i j := by
  run_tac withMainContext do
    let goal ← getMainGoal
    let proof ← lookup "h"
    let input ← clauseInput proof (← goal.getType) #["J"] #["I", "J"]
    let #[source] := input.parents | throwError "expected one parent"
    let parent := { source with clauseForm := false, proof }
    let input := { input with parents := #[parent], clauseLiterals? := none }
    let some result ← higherOrderEquality input "argument_congruence"
      | throwError "formula equality rule declined"
    goal.assign result

theorem positive_extensionality_clause (A : Prop) (f g : Nat → Nat)
    (h : ∀ x, A ∨ f x = g x) : A ∨ f = g := by
  run_tac replayEquality "positive_extensionality" #["X"] #[]

theorem positive_extensionality_retained_binder (A : Nat → Prop) (f g : Nat → Nat → Nat)
    (h : ∀ x y, f x y = g x y ∨ A x) : ∀ x, f x = g x ∨ A x := by
  run_tac replayEquality "positive_extensionality" #["X", "Y"] #["X"]

example (A : Nat → Prop) (f g : Nat → Nat) (h : ∀ x, A x ∨ f x = g x) : True := by
  run_tac withMainContext do
    let f ← lookup "f"
    let g ← lookup "g"
    let target ← mkEq f g
    let input ← clauseInput (← lookup "h") target #["X"] #[]
    if (← higherOrderEquality input "positive_extensionality").isSome then
      throwError "dropped a variable-dependent clause context"
  trivial

#print axioms argument_congruence_clause
#print axioms positive_extensionality_clause
#print axioms positive_extensionality_retained_binder
