import VampireHammer

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.use_portfolio false
set_option vampire.parallel false
set_option vampire.directProof false
set_option vampire.irEncoding false
set_option vampire.decomposeGoals false
set_option vampire.timeLimit 3

open Lean Elab Tactic VampireHammer.IR

private def checkSectionExport (fact connective : String) (exportProblem : TacticM Unit) :
    TacticM Unit := do
  let previous ← Core.getMessageLog
  Core.setMessageLog {}
  let output ← try
    withoutRecover exportProblem
    (← Core.getMessageLog).toList.mapM (·.data.toString)
  finally
    Core.setMessageLog previous
  let some rendered := output.find? (fun msg => msg.startsWith "th0:\n" || msg.startsWith "th1:\n")
    | throwError "expected native higher-order export"
  let some line := (rendered.splitOn "\n").find? fun line =>
      let head := (line.splitOn ",").head!
      line.contains ", axiom," && head.contains s!"_{fact}" && line.contains "_fst"
    | throwError "expected the translated section premise {fact}:\n{rendered}"
  unless line.contains "_fst" && line.contains connective && line.contains " > " do
    throwError "expected a function binder with an index guard: {line}"

universe u v

theorem guardedSectionUniversal {I : Type u} {B : I → Type v} (i : I)
    (f : (i : I) → B i) (P Q : ((i : I) → B i) → Prop)
    (all : ∀ g, P g) (step : ∀ g, P g → Q g) : Q f := by
  run_tac checkSectionExport "all" "=>" do
    let all ← `(irFact| $(mkIdent `all):ident)
    let step ← `(irFact| $(mkIdent `step):ident)
    evalTactic (← `(tactic| vampire_export only [$all, $step]))
  vampire only [all, step]

theorem guardedSectionExistential {I : Type u} {B : I → Type v} (i : I)
    (_f : (i : I) → B i) (P Q : ((i : I) → B i) → Prop)
    (witness : ∃ g, P g) (step : ∀ g, P g → Q g) : ∃ g, Q g := by
  run_tac checkSectionExport "witness" "&" do
    let witness ← `(irFact| $(mkIdent `witness):ident)
    let step ← `(irFact| $(mkIdent `step):ident)
    evalTactic (← `(tactic| vampire_export only [$witness, $step]))
  vampire only [witness, step]

theorem guardedPredicateBinder {I : Type u} {B : I → Type v} (i : I)
    (f g : (i : I) → B i) (substitute : ∀ P : ((i : I) → B i) → Prop, P f → P g)
    (Q R : ((i : I) → B i) → Prop) (h : Q f) (step : ∀ s, Q s → R s) : R g := by
  vampire only [substitute, h, step]

opaque SectionAnchor {I : Type u} {B : I → Type v} : ((i : I) → B i) → Prop

-- A closed application of a global head triggers grounding of the original
-- dependent binder. The general guarded premise must still reach Vampire.
theorem guardedSectionWithGroundMatch {I : Type u} {B : I → Type v} (i : I)
    (f g : (i : I) → B i) (R : ((i : I) → B i) → Prop)
    (all : ∀ {Family : I → Type v} (s : (i : I) → Family i), SectionAnchor s)
    (_anchor : SectionAnchor f)
    (step : ∀ s, SectionAnchor s → R s) : R g := by
  run_tac withMainContext do
    let raw ← #[`all, `_anchor].mapM fun name => do
      let some decl := (← getLCtx).findFromUserName? name
        | throwError "expected fixture assumption {name}"
      pure ({ name, statement := decl.type, proof? := some decl.toExpr } : Source)
    let grounded ← withOptions (vampire.irGuardedSections.set · false) <|
      Instances.groundUnrepresentable raw []
    if grounded.any (·.name == `all) then
      throwError "expected the unguarded schema to have an available specialization"
    checkSectionExport "all" "=>" do
      let all ← `(irFact| $(mkIdent `all):ident)
      let anchor ← `(irFact| $(mkIdent `_anchor):ident)
      let step ← `(irFact| $(mkIdent `step):ident)
      evalTactic (← `(tactic| vampire_export only [$all, $anchor, $step]))
  vampire only [all, _anchor, step]

def guardedBitFiber (A : Type u) : Bool → Type u
  | false => PUnit
  | true => A

theorem guardedSectionNamedFamily {A : Type u} (f : (i : Bool) → guardedBitFiber A i)
    (P Q : ((i : Bool) → guardedBitFiber A i) → Prop)
    (all : ∀ g, P g) (step : ∀ g, P g → Q g) : Q f := by
  run_tac checkSectionExport "all" "=>" do
    let all ← `(irFact| $(mkIdent `all):ident)
    let step ← `(irFact| $(mkIdent `step):ident)
    evalTactic (← `(tactic| vampire_export only [$all, $step]))
  vampire only [all, step]

-- A section of a family with an empty fibre cannot be inferred merely from
-- an inhabitant of its total space.
example (B : Bool → Type) (b : B false) (empty : B true → False) : Nonempty (PSigma B) := by
  have noSection : ∀ f : (i : Bool) → B i, False := fun f => empty (f true)
  -- noSection itself certifies emptiness. Export must omit the vacuous
  -- axiom even though it can express this binder using a guarded section.
  run_tac
    let previous ← Core.getMessageLog
    Core.setMessageLog {}
    try
      let noSection ← `(irFact| $(mkIdent `noSection):ident)
      withoutRecover <| evalTactic (← `(tactic| vampire_export only [$noSection]))
      let output ← (← Core.getMessageLog).toList.mapM (·.data.toString)
      unless output.any (fun msg => msg.contains "negated_conjecture" && !msg.contains "_noSection") do
        throwError "expected the vacuous section premise to be omitted"
    finally
      Core.setMessageLog previous
  fail_if_success have : False := by vampire only [noSection]
  exact ⟨⟨false, b⟩⟩

#print axioms guardedSectionUniversal
#print axioms guardedSectionExistential
#print axioms guardedPredicateBinder
#print axioms guardedSectionWithGroundMatch
#print axioms guardedSectionNamedFamily

theorem guardedSectionTransport {I : Type u} {B : I → Type v} {i j : I}
    (h : i = j) (x : B i) : PSigma.mk j (h ▸ x) = PSigma.mk i x := by
  vampire only []

-- The same payload at different indices can satisfy HEq, so HEq alone
-- supplies no equality of packed pairs.
example (_h : HEq (PUnit.unit : PUnit) (PUnit.unit : PUnit)) :
    PSigma.mk (β := fun _ : Bool => PUnit) false PUnit.unit ≠
      PSigma.mk (β := fun _ : Bool => PUnit) true PUnit.unit := by
  fail_if_success
    have equality :
        PSigma.mk (β := fun _ : Bool => PUnit) false PUnit.unit =
          PSigma.mk (β := fun _ : Bool => PUnit) true PUnit.unit := by
      vampire only [_h]
  intro equality
  cases congrArg PSigma.fst equality

#print axioms guardedSectionTransport

private theorem sigmaExistsSource {I : Type u} {B : I → Type v} (P : Sigma B → Prop) :
    (∃ x, P x) ↔ ∃ i b, P ⟨i, b⟩ :=
  ⟨fun ⟨⟨i, b⟩, h⟩ => ⟨i, b, h⟩, fun ⟨i, b, h⟩ => ⟨⟨i, b⟩, h⟩⟩

private theorem sigmaForallSource {I : Type u} {B : I → Type v} (P : Sigma B → Prop) :
    (∀ x, P x) ↔ ∀ i b, P ⟨i, b⟩ :=
  ⟨fun h i b => h ⟨i, b⟩, fun h ⟨i, b⟩ => h i b⟩

private def checkSigmaCarrier (exportProblem : TacticM Unit) : TacticM Unit := do
  let previous ← Core.getMessageLog
  Core.setMessageLog {}
  let output ← try
    withoutRecover exportProblem
    (← Core.getMessageLog).toList.mapM (·.data.toString)
  finally
    Core.setMessageLog previous
  let rendered := String.intercalate "\n" output
  unless rendered.contains "_Sigma" && !rendered.contains "_PSigma" do
    throwError "expected the existing Sigma to be the carrier:\n{rendered}"

set_option vampire.focusedSearch false in
theorem guardedSigmaExists {I : Type u} {B : I → Type v} (P : (i : I) → B i → Prop) :
    (∃ i b, P i b) ↔ ∃ s : Sigma B, P s.1 s.2 := by
  run_tac checkSigmaCarrier do
    evalTactic (← `(tactic| vampire_export only [Iff.symm, sigmaExistsSource]))
  vampire only [Iff.symm, sigmaExistsSource]

set_option vampire.focusedSearch false in
theorem guardedSigmaForall {I : Type u} {B : I → Type v} (P : (i : I) → B i → Prop) :
    (∀ i b, P i b) ↔ ∀ s : Sigma B, P s.1 s.2 := by
  run_tac checkSigmaCarrier do
    evalTactic (← `(tactic| vampire_export only [Iff.symm, sigmaForallSource]))
  vampire only [Iff.symm, sigmaForallSource]

#print axioms guardedSigmaExists
#print axioms guardedSigmaForall
