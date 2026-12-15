import VampireHammer.IR
import VampireHammer.IR.GuardedCarriers

open Lean Meta Elab VampireHammer VampireHammer.IR

private def expect (ok : Bool) (message : String) : MetaM Unit := do
  unless ok do throwError "guarded carrier regression: {message}"

private def withExport (statement : Expr)
    (check : Array Source → Problem → Output → MetaM Unit) : MetaM Unit := do
  withLocalDeclD `negatedGoal statement fun h => do
    let sources ← GuardedCarriers.encode #[{
      name := `goal, role := .negatedConjecture, statement, proof? := some h }]
    for source in sources do
      let some proof := source.proof? | throwError "guarded fact lost its proof"
      expect (← isDefEq source.statement (← inferType proof)) s!"invalid proof for {source.name}"
    let translated ← translate sources
    expect translated.rejected.isEmpty "one or more guarded facts were rejected"
    let (problem, output) ← renderProblem translated.problem
    check sources problem output

private def refutation (goal : TSyntax `term) (check : Array Source → Problem → Output → MetaM Unit) :
    Term.TermElabM Unit := do
  let goal ← instantiateMVars (← Term.elabTerm goal (some (mkSort .zero)))
  withExport (mkNot goal) check

private def status (output : Output) (args : Array String := #["--proof", "off"]) : MetaM String := do
  let configured := vampire.executable.get (← getOptions)
  let executable ← if configured.isEmpty then
      match ← IO.getEnv "VAMPIRE_BIN" with
      | some executable => pure executable
      | none => defaultVampireExecutable
    else pure configured
  runVampire executable output.text 3000 args

-- The negative control uses only the translated negation, so datatype
-- axioms from the wide route cannot interfere with finite saturation.
run_meta Term.TermElabM.run' do
  refutation (← `(∃ x : Fin 0, x = x)) fun _ _ output => do
    expect (output.dialect == .tf0) "Fin 0 rendered in a higher-order dialect"
    expect ((searchStatus (← status output)) == "Satisfiable") "Fin 0 was spuriously inhabited"

run_meta Term.TermElabM.run' do
  refutation (← `(∃ x : Fin 1, x.val = 0)) fun _ _ output => do
    expect (refutationStatuses.contains (searchStatus (← status output))) "Fin 1 lost its witness"

private opaque vecPred : Vector Nat 1 → Prop

run_meta Term.TermElabM.run' do
  refutation (← `((∀ x : Vector Nat 1, vecPred x) →
      (∀ y : Vector Nat 1, ∃ x : Vector Nat 1, x = y ∧ vecPred x))) fun _ _ output => do
    expect (output.dialect == .tf0) "a fixed-fiber predicate became higher-order"
    expect (output.text.contains "valid".toSlice) "the first-order guard was hidden"
    expect (output.text.contains "holds".toSlice) "the first-order predicate was hidden"
    expect (refutationStatuses.contains (searchStatus (← status output))) "predicate lifting lost its instances"

-- A predicate on a source constructor result uses the same lifted head as
-- its quantified occurrence, and membership of the result supplies the guard.
run_meta Term.TermElabM.run' do
  refutation (← `((∀ x : Vector Nat 1, vecPred x) → vecPred (Vector.replicate 1 0))) fun _ _ output => do
    expect (output.dialect == .tf0) "the predicate on a packed term became higher-order"
    expect (refutationStatuses.contains (searchStatus (← status output))) "the predicate's two forms did not align"

private def vecStep (n : Nat) (xs : Vector Nat n) : Vector Nat (n + 1) :=
  xs.push 0

run_meta Term.TermElabM.run' do
  refutation (← `(∀ (n : Nat) (x : Vector Nat n), ∃ y : Vector Nat (n + 1), y = vecStep n x)) fun sources _ output => do
    expect (output.dialect == .tf0) "the operation with a guarded input became higher-order"
    expect (sources.size == 2) "the operation did not generate one closure fact"
    expect (refutationStatuses.contains (searchStatus (← status output))) "closure did not supply the witness"
    let noClosure ← translate (sources.filter (·.role == .negatedConjecture))
    let (_, withoutClosure) ← renderProblem noClosure.problem
    expect ((searchStatus (← status withoutClosure)) == "Satisfiable") "the witness did not depend on operation closure"

-- Type parameters are the outer binders in TF1. The negated assertion
-- abstracts the type first and negates the term-quantified formula.
run_meta Term.TermElabM.run' do
  let statement ← Term.elabTerm (← `(∀ α : Type, ¬ (∀ (n : Nat) (a : α),
    ∃ y : Vector α (n + 1), y = Vector.replicate (n + 1) a))) (some (mkSort .zero))
  withExport (← instantiateMVars statement) fun _ _ output => do
    expect (output.dialect == .tf1) "the vector witness did not retain its type parameter"
    let verdict := searchStatus (← status output)
    expect (refutationStatuses.contains verdict) s!"polymorphic vector closure did not supply the witness ({verdict})"

-- Fin literals use the real modular value. In particular, treating the
-- spelling of a literal as its value would make this false claim provable.
run_meta Term.TermElabM.run' do
  refutation (← `(∃ x : Fin 2, x = (3 : Fin 2) ∧ x.val = 3)) fun _ _ output => do
    expect ((searchStatus (← status output)) == "Satisfiable") "an out-of-range Fin literal kept its spelling"

set_option vampire.parallel false
set_option vampire.irInstances false
set_option vampire.directProof false
set_option vampire.decomposeGoals false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 3

example (n : Nat) : ∀ x : Fin n, x.val < n := by
  vampire only

example : ¬ (∃ x : Fin 0, x = x) := by
  vampire only

example {α : Type u} (n : Nat) (a : α) : ∃ x : Vector α (n + 1), x = Vector.replicate (n + 1) a := by
  vampire only

-- Fixed-index goals retain their canonical Nat order and membership facts
-- on the wide route even when the supplied lemma's binder is guarded.
set_option vampire.focusedSearch false in
example {n : Nat} {a b : Fin n} : a.val < b.val ↔ a < b := by
  vampire only [Iff.rfl]

set_option vampire.focusedSearch false in
example {n : Nat} (_a : Fin n) : 0 < n := by
  vampire only [Fin.pos]


set_option vampire.focusedSearch false in
example (n : Nat) [NeZero n] : (⟨0, Nat.pos_of_neZero n⟩ : Fin n) = 0 := by
  vampire only [Nat.pos_of_neZero]


-- Preserve a specialized native comparison head while making its order
-- available to a selected theorem stated over natural numbers.
set_option vampire.focusedSearch false in
example {n : Nat} {a b : Fin (n + 1)}
    (rule : ∀ x : Fin (n + 1), x < Fin.last n ↔ x ≠ Fin.last n)
    (hb : b ≠ Fin.last n) (hab : a ≤ b) : a ≠ Fin.last n := by
  vampire only [rule, hb, hab, Nat.not_lt_of_le]


-- A local comparison keeps its own instance. The bridge joins only the
-- standard Fin ordering to the corresponding natural-number ordering.
run_meta Term.TermElabM.run' do
  let statement ← Term.elabTerm (← `(∀ (n : Nat) (a b : Fin n),
    a < b ∧ @LT.lt (Fin n) ⟨fun x y => y.val < x.val⟩ a b)) none
  forallBoundedTelescope (← instantiateMVars statement) (some 3) fun _ body => do
    let sources ← GuardedCarriers.comparisonBridges #[{ name := `orders, statement := body }]
    let #[_, bridge] := sources | throwError "expected just the standard ordering bridge"
    let some (left, _) := bridge.statement.iff? | throwError "expected an ordering equivalence"
    expect (left == body.appFn!.appArg!) "a nonstandard ordering received the standard bridge"
    let some proof := bridge.proof? | throwError "expected a checked ordering equivalence"
    expect (← isDefEq (← inferType proof) bridge.statement) "invalid ordering bridge proof"


private opaque binaryVectorRelation (α : Type) (n m : Nat) :
    Vector α n → Vector α m → Prop

-- Both indices and both carrier quantifiers remain visible in TF1.
run_meta Term.TermElabM.run' do
  let statement ← Term.elabTerm (← `(∀ α : Type, ¬ (∀ (n m : Nat) (a : α),
    (∀ x : Vector α n, ∀ y : Vector α m, binaryVectorRelation α n m x y) →
    ∃ x : Vector α n, ∃ y : Vector α m,
      x = Vector.replicate n a ∧ y = Vector.replicate m a ∧ binaryVectorRelation α n m x y))) none
  withExport (← instantiateMVars statement) fun _ _ output => do
    expect (output.dialect == .tf1) "independent binary fibers did not stay in TF1"
    expect (output.text.contains "holdsPairAt".toSlice) "the binary relation was atomized"
    expect (refutationStatuses.contains (searchStatus (← status output))) "binary polymorphic guards lost the witnesses"

private inductive BinaryToken : Bool → Type where
  | present : BinaryToken true

private opaque binaryTokenRelation (i j : Bool) : BinaryToken i → BinaryToken j → Prop

run_meta Term.TermElabM.run' do
  refutation (← `(∃ x : BinaryToken false, ∃ y : BinaryToken true,
      binaryTokenRelation false true x y)) fun _ _ output => do
    expect (output.dialect == .tf0) "the binary empty-fiber control became higher-order"
    expect (output.text.contains "holdsPairAt".toSlice) "the empty-fiber relation was atomized"
    expect ((searchStatus (← status output)) == "Satisfiable") "a binary relation inhabited an empty fiber"

set_option vampire.focusedSearch false in
example {α : Type} (n m : Nat) (a : α)
    (all : ∀ x : Vector α n, ∀ y : Vector α m, binaryVectorRelation α n m x y) :
    ∃ x : Vector α n, ∃ y : Vector α m,
      x = Vector.replicate n a ∧ y = Vector.replicate m a ∧ binaryVectorRelation α n m x y := by
  vampire only [all]


-- This proof uses a schematic TF1 certificate first. If that certificate
-- lacks sort evidence, Lean still checks an independently grounded proof.
set_option vampire.focusedSearch false in
example
    (impossible : ∀ α : Type, ¬ (∀ (n m : Nat) (a : α),
      (∀ x : Vector α n, ∀ y : Vector α m, binaryVectorRelation α n m x y) →
      ∃ x : Vector α n, ∃ y : Vector α m,
        x = Vector.replicate n a ∧ y = Vector.replicate m a ∧ binaryVectorRelation α n m x y)) :
    False := by
  vampire only [impossible]


private theorem closedEmpty : ∀ x : Empty, x = x := fun _ => rfl
private theorem unarySchematic : ∀ (α : Type) (x : α), x = x := fun _ _ => rfl

run_meta do
  let sources ← #[``closedEmpty, ``unarySchematic].mapM fun name => do
    let proof := mkConst name
    return { name, statement := ← inferType proof, proof? := some proof : Source }
  let translation ← translate sources
  expect translation.rejected.isEmpty "the empty recovery candidate was not exported"
  expect (translation.problem.sig.tycons.size == 1) "expected Empty to be the only closed candidate"
  expect (← translation.problem.closedUnaryInstance? []).isNone "the recovery selected an empty sort"

private def checkGroundRecoveryDisabled : Tactic.TacticM Unit := do
  let saved ← getTraceState
  let hypothesis := mkIdent `impossible
  try
    let result ← observing <| withOptions (·.setBool `trace.vampire.routes true) do
      Tactic.withoutRecover <| Tactic.evalTactic (← `(tactic| vampire only [$hypothesis:ident]))
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    expect (!(messages.any (·.contains "retrying an independently grounded instance".toSlice)))
      "the proof-directed option did not disable replay recovery"
    -- Direct native replay may learn how to check this certificate later.
    if let .error error := result then
      if error.isInterrupt || error.isRuntime then throw error
      let message ← error.toMessageData.toString
      expect (message.contains "no `Nonempty` instance or local value".toSlice)
        s!"disabling recovery lost the original replay error: {message}"
      Tactic.evalTactic (← `(tactic| {
        apply $hypothesis:ident Nat
        intro n m a all
        exact ⟨_, _, rfl, rfl, all _ _⟩
      }))
  finally
    setTraceState saved

set_option vampire.focusedSearch false in
set_option vampire.irProofDirectedGrounding false in
example
    (impossible : ∀ α : Type, ¬ (∀ (n m : Nat) (a : α),
      (∀ x : Vector α n, ∀ y : Vector α m, binaryVectorRelation α n m x y) →
      ∃ x : Vector α n, ∃ y : Vector α m,
        x = Vector.replicate n a ∧ y = Vector.replicate m a ∧ binaryVectorRelation α n m x y)) :
    False := by
  run_tac checkGroundRecoveryDisabled


-- Projecting a constructor or cast in a Nat equality still exposes the
-- modulo value to a selected natural-number premise.
set_option vampire.focusedSearch false in
example {n a : Nat} [NeZero n] (h : a < n) :
    (Fin.ofNat n a).val = a := by
  vampire only [Nat.mod_eq_of_lt, h]


private def wrappedNumber (n : Nat) : Subtype (fun _ : Nat => True) := ⟨n, trivial⟩

run_meta Term.TermElabM.run' do
  let claim ← Term.elabTerm (← `(wrappedNumber 0 = wrappedNumber 1)) (some (mkSort .zero))
  let statement := mkNot (← instantiateMVars claim)
  withLocalDeclD `negatedGoal statement fun h => do
    let projected ← SubtypeProjection.encodeGoal {
      name := `subtype_counterexample, role := .negatedConjecture, statement, proof? := some h }
    expect (projected.statement != statement) "the false subtype equality did not exercise projection"
    let some proof := projected.proof? | throwError "the subtype projection lost its proof"
    expect (← isDefEq projected.statement (← inferType proof)) "the subtype projection has an invalid proof"
    let translation ← translate #[projected]
    let (_, output) ← renderProblem translation.problem
    expect ((searchStatus (← status output)) == "Satisfiable") "projection proved an unrelated false subtype equality"

private abbrev WrappedList := Subtype (fun _ : List Nat => True)

private def appendEmpty (xs : WrappedList) : WrappedList :=
  ⟨xs.val ++ [], trivial⟩

set_option vampire.focusedSearch false in
example (xs : WrappedList) : appendEmpty xs = xs := by
  vampire only [List.append_nil]


-- The predicate truly takes a membership proof. Proof irrelevance makes
-- the two guarded spellings definitionally equal after rebuilding Fin.
set_option vampire.focusedSearch false in
example {n : Nat} (p : ∀ k, k < n → Prop) :
    (∃ k, ∃ h : k < n, p k h) ↔ ∃ k : Fin n, p k.val k.isLt := by
  vampire only []

set_option vampire.focusedSearch false in
example {n : Nat} (p : ∀ k, k < n → Prop) :
    (∀ k (h : k < n), p k h) ↔ ∀ k : Fin n, p k.val k.isLt := by
  vampire only []

run_meta Term.TermElabM.run' do
  refutation (← `(((∃ k : Fin 1, k.val = k.val) ↔ ∃ k : Fin 1, k.val ≠ k.val))) fun _ _ output => do
    expect ((searchStatus (← status output)) == "Satisfiable") "distinct finite predicates were identified"
