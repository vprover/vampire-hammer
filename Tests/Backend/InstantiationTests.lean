import VampireHammer.Backend.Instantiation

open Lean Meta Elab Tactic
open VampireHammer.Backend
open VampireHammer.Backend.Internal

/-! Parent binder names are local to each clause, even when their sorts differ.
This is the resolution shape following functional Skolem replay: both parents
use `X0`, with substitutions `X0 ↦ a` and `X0 ↦ sk(a)` respectively. -/

private def checkParentLocalNames (left right a sk : Expr) : MetaM Unit := do
  let makeParent (name : String) (proof : Expr) : MetaM ParentProof := do
    pure {
      parent := { name }
      binders := #[{ name := "X0" }]
      existentialVariables := #[], componentBinders := #[]
      target := ← inferType proof, clauseForm := false, clauseLiterals? := none
      cnfCandidates := pure none, proof }
  let parents ← #[makeParent "left" left, makeParent "right" right].mapM id
  let input : RuleInput := {
    step := {
      name := "resolution", binders := #[]
      parents := parents.map (·.parent), sourceFact? := none, inference? := none
      clausePhase := false }
    target := mkConst ``False, clauseLiterals? := none, parents
    sourceProof? := none, sourceFVars := #[]
    symbols := ({} : Std.HashMap String Expr).insert "a" a |>.insert "sk" sk }
  let substitutions : Array ParentSubstitution := #[
    { parent := "left", bindings := #[("X0", .atom "a")] },
    { parent := "right", bindings := #[("X0", .application "sk" #[.atom "a"])] }]
  let some instances ← instantiateParents input substitutions #[]
    | throwError "rejected differently sorted parent-local X0 binders"
  for (proof, type) in instances do
    unless ← isTypeCorrect proof do throwError "ill-typed parent instantiation"
    unless ← isDefEq (← inferType proof) type do throwError "incorrect instance type"
  let erased := substitutions.map fun s => { s with bindings := #[] }
  let some omitted ← instantiateParents input erased #[]
    | throwError "confused erased parent-local X0 binders"
  for (proof, type) in omitted do
    check proof
    unless ← isDefEq (← inferType proof) type do throwError "incorrect erased instance"
  -- The same spelling must not allow an ill-sorted explicit substitution.
  let wrong := substitutions.set! 1 {
    parent := "right", bindings := #[("X0", .atom "a")] }
  if (← instantiateParents input wrong #[]).isSome then
    throwError "accepted a Nat argument for a Bool binder"

example (a : Nat) (sk : Nat → Bool)
    (left : ∀ _ : Nat, True) (right : ∀ _ : Bool, True) : True := by
  run_tac withMainContext do
    let lookup (name : String) : MetaM Expr := do
      for declaration in ← getLCtx do
        if declaration.userName.toString == name then return declaration.toExpr
      throwError "missing local {name}"
    let left ← lookup "left"
    let right ← lookup "right"
    let a ← lookup "a"
    let sk ← lookup "sk"
    checkParentLocalNames left right a sk
  trivial

-- A function can exist without any closed value of its codomain.
set_option linter.unusedVariables false in
example (α β : Type) (f : α → β) (h : ∀ _ : α → β, True) (g : ∀ _ : α → α, True) : True := by
  run_tac withMainContext do
    for name in [`h, `g] do
      let proof ← getFVarFromUserName name
      let parent : ParentProof := {
        parent := { name := "p" }, binders := #[{ name := "X" }]
        existentialVariables := #[], componentBinders := #[]
        target := ← inferType proof, clauseForm := false, clauseLiterals? := none
        cnfCandidates := pure none, proof }
      let input : RuleInput := {
        step := { name := "step", binders := #[], parents := #[parent.parent]
                  sourceFact? := none, inference? := none, clausePhase := false }
        inhabitants := #[← getFVarFromUserName `f]
        target := mkConst ``True, clauseLiterals? := none, parents := #[parent]
        sourceProof? := none, sourceFVars := #[], symbols := {} }
      let some result ← instantiateParents input #[{parent := "p", bindings := #[]}] #[]
        | throwError "could not instantiate function in {name}"
      check result[0]!.1
  trivial
