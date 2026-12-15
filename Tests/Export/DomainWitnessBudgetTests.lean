import VampireHammer.Export.Inhabitation

open Lean Meta Elab Tactic

private partial def withIrrelevantFunctions (type : Expr) (count : Nat)
    (functions : Array Expr) (k : Array Expr → MetaM Unit) : MetaM Unit := do
  if count == 0 then return ← k functions
  withLocalDeclD `irrelevant type fun function =>
    withIrrelevantFunctions type (count - 1) (functions.push function) k

-- More unrelated functions than the application budget must not hide the
-- one function that actually returns the missing domain.
elab "check_witness_filter " point:term ", " function:term : tactic => withMainContext do
  let point ← instantiateMVars (← Term.elabTerm point none)
  let function ← instantiateMVars (← Term.elabTerm function none)
  let target ← inferType (mkApp function point)
  let irrelevant ← mkArrow (← inferType point) (mkConst ``Nat)
  withIrrelevantFunctions irrelevant 72 #[] fun functions => do
    let witness? ← VampireHammer.Export.Internal.localDomainWitness target
      (functions ++ #[point, function]) (← IO.mkRef 64) 3
    let some witness := witness? | throwError "unrelated result types exhausted witness recovery"
    unless ← isDefEq (← inferType witness) target do throwError "recovered witness has the wrong type"
    checkWithKernel witness

example {α β : Type} (a : α) (f : α → β) : True := by
  check_witness_filter a, f
  trivial

-- A vertex suffices to inhabit a quotient of pairs. Neither the carrier nor
-- its constructors have to occur as symbols in the exported problem.
set_option vampire.onlyFacts true in
run_meta do
  withLocalDeclD `α (.sort .one) fun α =>
  withLocalDeclD `a α fun a => do
    let pairs := mkApp2 (mkConst ``Prod [.zero, .zero]) α α
    let target ← mkAppM ``Quot #[mkApp (mkConst ``Eq [.one]) pairs]
    let find (candidates : Array Expr) (budget depth : Nat) := do
      VampireHammer.Export.Internal.localDomainWitness target candidates (← IO.mkRef budget) depth
    let some witness ← find #[a] 2 2 | throwError "could not inhabit the quotient of pairs"
    checkWithKernel witness
    unless ← isDefEq (← inferType witness) target do throwError "wrong quotient witness type"
    if (← find #[] 2 2).isSome then throwError "invented an inhabitant of a possibly empty type"
    if (← find #[a] 1 2).isSome then throwError "constructor search exceeded its budget"
    if (← find #[a] 2 1).isSome then throwError "constructor search exceeded its depth"
