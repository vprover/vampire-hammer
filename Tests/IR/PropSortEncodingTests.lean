import VampireHammer.IR.Frontend

open Lean Meta VampireHammer VampireHammer.IR

namespace PropSortEncodingTests

private opaque testFn (α : Type) (f : Nat → α) : Prop
private opaque payload : Nat → Prop
private opaque accept : Prop → Prop
private opaque value : Prop

private def exercise (inputs : Array Source) (dialect : Dialect) (replay : Bool) : MetaM Unit := do
  let base ← translate inputs
  unless base.rejected.isEmpty do throwError "expected every input to translate"
  let (p, ho) ← renderProblem base.problem
  unless ho.dialect.higherOrder do throwError "expected a higher-order fixture"
  if (← withOptions (·.setBool `vampire.irEncoding false) (encodedAttempt? p ho)).isSome then
    throwError "ignored disabled first-order encoding"
  let some (encoded, output) ← encodedAttempt? p ho | throwError "missing first-order encoding"
  unless output.dialect == dialect do throwError "unexpected dialect {output.dialect}"
  for (input, i) in p.facts.zipIdx do
    let some fact := encoded.facts[i]? | throwError "lost {input.name}"
    unless input.name == fact.name && input.role == fact.role && input.proof? == fact.proof? do
      throwError "changed {input.name}"
  for (fact, i) in encoded.facts.zipIdx do
    let some proof := fact.proof? | throwError "missing proof of {fact.name}"
    Meta.check proof
    let statement ← encoded.sig.interpFact fact
    Meta.check statement
    unless ← isDefEq (← inferType proof) fact.statement do throwError "incorrect proof of {fact.name}"
    let expected ← if let some before := p.facts[i]? then p.sig.interpFact before else pure fact.statement
    unless ← isDefEq statement expected do throwError "incorrect interpretation of {fact.name}"
  if replay then
    let stdout ← runVampire "Tests/testdata/scripts/local-vampire.sh" output.text 2000 (proofArguments dialect)
    let .ok decoded ← decodeProof encoded output stdout | throwError "no decodable refutation"
    decoded.validate encoded
    let proof ← IR.Replay.replay encoded output decoded
    Meta.check proof
    unless ← isDefEq (← inferType proof) (mkConst ``False) do throwError "replay proof failed"

private def inputs (terms : Array (Elab.Term.TermElabM Syntax)) (dialect : Dialect)
    (replay := false) : MetaM Unit := do
  let statements ← terms.mapM fun term => Elab.Term.TermElabM.run' do
    instantiateMVars (← Elab.Term.elabTerm (← term) (some (mkSort .zero)))
  let rec go (i : Nat) (sources : Array Source) : MetaM Unit := do
    if h : i < statements.size then
      let role := if i + 1 == statements.size then Role.negatedConjecture else .axiom
      let name := Name.mkSimple s!"source{i}"
      withLocalDeclD name statements[i] fun proof =>
        go (i + 1) (sources.push { name, statement := statements[i], role, proof? := some proof })
    else exercise sources dialect replay
  go 0 #[]

-- A polymorphic fact expects Arrow(Nat, α), but payload has type Pred(Nat).
run_meta inputs #[`(∀ (α : Type) (f : Nat → α), testFn α f), `(¬ testFn Prop payload)] .tf1 true

-- A predicate-valued lambda needs its logical body as a data argument.
run_meta inputs #[`(¬ testFn Prop (fun _ => value ∨ False))] .tf0

-- The existing conditional encoding changes the Decidable instance.
-- The conversion must preserve that IR interpretation and source proof.
run_meta inputs #[`(¬ testFn Prop (fun i => if i = 0 then value else False))] .tf0

-- Prop in an argument position of an arrow would be a $o type parameter.
-- The proof needs the conversion from a boxed disjunction back to a formula.
run_meta inputs #[`(∀ (α : Type) (f : Prop → α) (p : Prop), accept p → p),
  `(accept (value ∨ False)), `(¬ (value ∨ False))] .tf1 true

-- No occurrence of Prop in an explicit type argument or binder.
private opaque consume : (Prop → Nat) → Prop
private opaque takeProp : Prop → Nat
run_meta inputs #[`(∀ (α : Type) (_x : α), consume takeProp → consume takeProp),
  `(¬ consume takeProp)] .tf1

-- The equality needs both the formula and the data representation.
run_meta inputs #[`(∀ (α : Type) (f : Prop → α) (p : Prop), accept p → p),
  `(accept value), `(¬ (value = True))] .tf1 true

-- A conditional may itself return the function being applied. Exercise
-- the raw IR before the higher-order rendering installs conditional laws.
run_meta do
  let statement ← Elab.Term.TermElabM.run' do
    instantiateMVars (← Elab.Term.elabTerm (← `(¬ testFn Prop
      (fun i => (if i = 0 then payload else Eq 2) i))) (some (mkSort .zero)))
  let base ← translate #[{ name := `goal, statement, role := .negatedConjecture }]
  let some encoded ← Encoding.encodeWithPropSort base.problem | throwError "missing encoding"
  let .ok _ := encoded.toTPTP .tf0 | throwError "expected TF0"

end PropSortEncodingTests
