import VampireHammer.IR
import VampireHammer.IR.GuardedCarriers

open Lean Meta Elab VampireHammer.IR

private structure SizedBuffer (α : Type) (size : Nat) where
  items : Array α
  size_eq : items.size = size

private inductive SizedToken : Nat → Type where
  | token (n : Nat) : SizedToken (n + 1)

private structure ParameterMarker (_size : Nat) where
  payload : Nat

private structure OrdinaryBox (α : Type) where
  payload : α

private class IndexedDictionary (size : Nat) where
  payload : Nat
  size_eq : payload = size

private opaque bufferPredicate (n : Nat) : SizedBuffer Nat n → Prop
private opaque vectorPredicate (n : Nat) : Vector Nat n → Prop
private opaque tokenPredicate (n : Nat) : SizedToken n → Prop
private opaque markerPredicate (n : Nat) : ParameterMarker n → Prop
private opaque boxPredicate : OrdinaryBox Nat → Prop
private opaque dictionaryPredicate (n : Nat) : IndexedDictionary n → Prop

private def checkExport (term : TSyntax `term) (guarded : Bool) : Term.TermElabM Unit := do
  let statement ← instantiateMVars (← Term.elabTerm term (some (mkSort .zero)))
  withLocalDeclD `negated statement fun proof => do
    let source : Source := { name := `goal, role := .negatedConjecture, statement, proof? := some proof }
    let encoded ← GuardedCarriers.encode #[source]
    let result := encoded[0]!
    unless (result.statement != statement) == guarded do
      throwError "incorrect metadata-based guard decision for {statement}"
    let some evidence := result.proof? | throwError "missing encoded proof"
    Meta.check evidence
    unless ← isDefEq (← inferType evidence) result.statement do
      throwError "guarded assertion changed meaning"
    if guarded then
      let translated ← translate encoded
      unless translated.rejected.isEmpty do throwError "guarded assertion failed to translate"
      let (_, output) ← renderProblem translated.problem
      unless output.dialect == .tf0 && output.text.contains "valid".toSlice &&
          output.text.contains "holdsAt".toSlice do
        throwError "guarded statement did not export a first-order membership predicate"

run_meta Term.TermElabM.run' do
  checkExport (← `(¬ (∀ (n : Nat) (x : SizedBuffer Nat n), bufferPredicate n x))) true
  checkExport (← `(¬ (∀ (n : Nat) (x : Vector Nat n), vectorPredicate n x))) true
  checkExport (← `(¬ (∀ (n : Nat) (x : SizedToken n), tokenPredicate n x))) true
  checkExport (← `(¬ (∀ (n : Nat) (x : ParameterMarker n), markerPredicate n x))) false
  checkExport (← `(¬ (∀ (x : OrdinaryBox Nat), boxPredicate x))) false
  checkExport (← `(¬ (∀ (n : Nat) (x : IndexedDictionary n), dictionaryPredicate n x))) false

private def replicateBuffer {α : Type} (n : Nat) (x : α) : SizedBuffer α n :=
  ⟨Array.replicate n x, by simp⟩

-- A nonempty carrier is only usable at the actual index of the witness.
set_option vampire.directProof false in
set_option vampire.focusedSearch false in
set_option vampire.cache false in
set_option vampire.parallel false in
set_option vampire.use_portfolio false in
set_option vampire.timeLimit 3 in
example (n a : Nat) : ∃ x : SizedBuffer Nat (n + 1), x = replicateBuffer (n + 1) a := by
  vampire only
