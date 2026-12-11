import VampireHammer

/-! Datatype declarations (`vampire.datatypes`): the recursive inductive types
a problem mentions become Vampire `datatype` units, after the declarations of
their sort and constructors, one per type constructor in TF1 and one per
ground instance in TF0. `Nat` also gets the bridges `0 = Nat.zero` and
`n + 1 = Nat.succ n`. Both renderings include the induction law specialized
to the goal. `vampire_export` shows both renderings without running the prover. -/

set_option vampire.executable "/missing-vampire-datatype-export"
set_option vampire.datatypes true

inductive DTree where
  | leaf
  | node (l r : DTree)

def DTree.size : DTree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size

theorem dtree_size_node (l r : DTree) : (DTree.node l r).size = l.size + r.size := rfl

def dapp {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: dapp xs ys

theorem dapp_nil {α : Type} (ys : List α) : dapp [] ys = ys := rfl
theorem dapp_cons {α : Type} (x : α) (xs ys : List α) : dapp (x :: xs) ys = x :: dapp xs ys := rfl

open Lean Elab Tactic

-- Exercise the public export tactic while allowing unrelated changes in fact
-- ordering, generated names and the numbering of TPTP symbols.
private def checkDatatypeExport (dialect : String)
    (constructors : Array (String × String × String)) (bridges : Array String)
    (exportProblem : TacticM Unit) : TacticM Unit := do
  let previous ← Core.getMessageLog
  Core.setMessageLog {}
  let output ← try
    withoutRecover exportProblem
    (← Core.getMessageLog).toList.mapM (·.data.toString)
  finally
    Core.setMessageLog previous
  let some ordinary := output.find? (·.startsWith s!"{dialect}:\n")
    | throwError "Missing {dialect} export"
  let some datatypes := output.find? (·.startsWith s!"{dialect} (datatypes):\n")
    | throwError "Missing {dialect} datatype export"
  if ordinary.contains ", datatype," then
    throwError "Unexpected datatype declaration in the ordinary export"
  let declarations := (datatypes.splitOn "\n").filter (·.contains ", datatype,")
  unless declarations.length == constructors.size do
    throwError "Unexpected datatype declarations: {declarations}"
  for (type, first, second) in constructors do
    unless declarations.any (fun line => line.contains s!"_{type}: [" &&
        line.contains s!"_{first}, " && line.endsWith s!"_{second}]).") do
      throwError "Missing {type} datatype with constructors {first} and {second}"
  for rendered in [ordinary, datatypes] do
    unless rendered.contains "_induction_law_" do
      throwError "Missing the specialized induction law"
    for bridge in bridges do
      unless rendered.contains bridge do throwError "Missing datatype bridge {bridge}"

set_option vampire.irEquationClosure false in
example (t : DTree) : 0 < t.size := by
  run_tac do
    checkDatatypeExport "tf0" #[("Nat", "zero", "succ"), ("DTree", "leaf", "node")]
      #["_zero_bridge_fact, axiom,", "_succ_bridge_fact, axiom,"] do
      evalTactic (← `(tactic| vampire_export only [dtree_size_node]))
  induction t with
  | leaf => decide
  | node l r hl _ => exact Nat.add_pos_left hl r.size

set_option vampire.irInstances false in
set_option vampire.irEquationClosure false in
example {α : Type} [Nonempty α] (xs : List α) : dapp xs [] = xs := by
  run_tac checkDatatypeExport "tf1" #[("List", "nil", "cons")] #[] do
    evalTactic (← `(tactic| vampire_export only [dapp_nil, dapp_cons]))
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [dapp_cons, ih]
