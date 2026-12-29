import VampireHammer.IR

/-! Translation, interpretation and TPTP rendering of the polymorphic IR,
without running Vampire. -/

open Lean Meta Elab VampireHammer.IR

private def expect (condition : Bool) (message : String) : MetaM Unit :=
  unless condition do throwError "IR test failed: {message}"

private def contains (text part : String) : Bool := (text.splitOn part).length > 1

private def ok (result : Except String α) : MetaM α :=
  match result with
  | .ok value => pure value
  | .error e => throwError "IR test failed: {e}"

private def fails (result : Except String α) (message : String) : MetaM Unit :=
  match result with
  | .ok _ => throwError "IR test failed: expected an error containing {message}"
  | .error e => expect (contains e message) s!"expected {message}, got: {e}"

/-- Translate closed statements given as terms. -/
private def translateStatements (statements : Array (Name × Expr)) : MetaM Translation :=
  translate (statements.map fun (name, statement) => { name, statement })

theorem ir_append_nil {α : Type u} (xs : List α) : xs ++ [] = xs := List.append_nil xs

-- Two distinct premises can have the same display name (e.g. shadowed local hypotheses).
run_meta do
  let appendType := (← getConstInfo `ir_append_nil).type
  let reverseType := (← getConstInfo `List.reverse_reverse).type
  let groundType ← Term.TermElabM.run' <|
    Term.elabTerm (← `(∀ xs : List Nat, xs = xs)) none
  let t ← translateStatements
    #[(`same, appendType), (`same, reverseType), (`ground, ← instantiateMVars groundType)]
  expect t.rejected.isEmpty "a shared-name premise was rejected"
  let ground ← t.problem.monomorphize []
  expect ((ground.facts.filter (·.name == `same)).size == 2)
    "grounding lost a polymorphic premise with a shared name"

-- A TF1 proof may use extensionality at types outside Type. Both schemas
-- must survive grounding at the fixed universes of the declaration.
run_meta do
  withLocalDeclD `α (mkSort (.succ (.param `u))) fun α =>
  withLocalDeclD `β (mkSort (.succ (.param `v))) fun β => do
    let statement ← withLocalDeclD `f (← mkArrow α β) fun f => do
      withLocalDeclD `p (← mkArrow α (mkSort .zero)) fun p => do
        mkForallFVars #[f, p] (mkAnd (← mkEq f f) (← mkEq p p))
    let schematic := (← getConstInfo `ir_append_nil).type
    let t ← translate #[{ name := `goal, statement }, { name := `lemma, statement := schematic }]
      (fixedLevels := [`u, `v])
    for (name, reason) in t.rejected do throwError "{name} rejected: {reason}"
    let some encoded ← Encoding.encode t.problem | throwError "expected a first-order encoding"
    let ground ← encoded.monomorphize [`u, `v]
    let laws := ground.facts.filter (·.name == `function_ext)
    expect (laws.size == 2) "grounding lost function or predicate extensionality"
    for law in laws do
      let some proof := law.proof? | throwError "ground extensionality has no proof"
      check proof
      expect (← isDefEq (← inferType proof) law.statement) "incorrect ground extensionality proof"

-- Conditional laws generated before grounding should remain available
-- when the branch type belongs to a fixed, nonzero universe.
run_meta do
  let level := Level.succ (.param `u)
  withLocalDeclD `α (mkSort level) fun α =>
  withLocalDeclD `x α fun x =>
  withLocalDeclD `c (mkSort .zero) fun c => do
    let term := mkApp5 (mkConst ``ite [level]) α c (mkApp (mkConst ``Classical.propDecidable) c) x x
    let schematic := (← getConstInfo `ir_append_nil).type
    let t ← translate #[
      { name := `goal, statement := ← mkEq term x }, { name := `lemma, statement := schematic }]
      (fixedLevels := [`u])
    for (name, reason) in t.rejected do throwError "{name} rejected: {reason}"
    let ground ← (← t.problem.withIteAxioms).monomorphize [`u]
    for name in [`ite_true, `ite_false] do
      let some law := ground.facts.find? (·.name == name) | throwError "grounding lost {name}"
      let some proof := law.proof? | throwError "{name} has no proof"
      check proof
      expect (← isDefEq (← inferType proof) law.statement) s!"incorrect ground proof of {name}"

private def sharedLevels {α β : Type u} (a : α) (_ : β) := a

-- The two arguments of this partial application must range over one
-- common universe, independently of the fixed level of the use site.
run_meta do
  let level := Level.succ (.param `u)
  withLocalDeclD `α (mkSort level) fun α =>
  withLocalDeclD `β (mkSort level) fun β => do
    let f := mkApp2 (mkConst ``sharedLevels [.param `u]) α β
    let schematic := (← getConstInfo `ir_append_nil).type
    let t ← translate #[
      { name := `goal, statement := ← mkEq f f }, { name := `lemma, statement := schematic }]
      (fixedLevels := [`u])
    for (name, reason) in t.rejected do throwError "{name} rejected: {reason}"
    let some encoded ← Encoding.encode t.problem | throwError "expected a first-order encoding"
    let some law := encoded.facts.find? (fun f => contains f.name.toString "_0_def")
      | throwError "no partial application equation"
    let #[(_, sort₀), (_, sort₁)] := law.tyParams | throwError "expected two type parameters"
    expect (sort₀ == sort₁) "partial application discarded the shared universe"
    let ground ← encoded.monomorphize [`u]
    let some instance_ := ground.facts.find? (·.name == law.name)
      | throwError "grounding lost a partial application"
    let some proof := instance_.proof? | throwError "partial application has no proof"
    check proof
    expect (← isDefEq (← inferType proof) instance_.statement) "incorrect partial application proof"

private def QuotList (α : Type u) : Type u :=
  Quot (fun xs ys : List α => xs = ys)

private abbrev OptionalQuotList (α : Type u) := Option (QuotList α)

-- Reifying a type definition at a composite argument must agree with
-- instantiating its IR schema, regardless of which spelling is visited first.
run_meta do
  withLocalDeclD `α (.sort .one) fun α =>
  withLocalDeclD `β (.sort .one) fun β => do
    let prod := mkApp2 (mkConst ``Prod [.zero, .zero]) α β
    for name in [``QuotList, ``OptionalQuotList] do
      let family := mkConst name [.zero]
      for instantiatedFirst in [false, true] do
        let check : ReifyM Unit := do
          let generic := Reify.reifyType (mkApp family α)
          let instantiated := Reify.reifyType (mkApp family prod)
          let (schema, actual) ← if instantiatedFirst then do
            let actual ← instantiated
            pure (← generic, actual)
          else
            pure (← generic, ← instantiated)
          let argument ← Reify.reifyType prod
          expect (schema.subst #[argument] == actual) s!"substitution changed the IR family for {name}"
          if name == ``OptionalQuotList then
            let expanded := mkApp (mkConst ``Option [.zero]) (mkApp (mkConst ``QuotList [.zero]) prod)
            expect (actual == (← Reify.reifyType expanded)) "the structural alias was not unfolded"
        discard <| (check.run { tyVars := #[α.fvarId!, β.fvarId!] }).run {}

private inductive PairRel (α : Type u) : α × α → α × α → Prop
  | refl (a : α × α) : PairRel α a a

private abbrev PairQuot (α : Type u) := Quot (PairRel α)

-- A normalized goal can spell a type as a quotient even though a lemma or
-- constant signature uses the alias. Check substitution at a composite type
-- in both declaration orders, including the Lean interpretation of the sort.
run_meta do
  withLocalDeclD `α (.sort .one) fun α =>
  withLocalDeclD `β (.sort .one) fun β => do
    let prod := mkApp2 (mkConst ``Prod [.zero, .zero]) α β
    let alias := mkConst ``PairQuot [.zero]
    let expanded ← mkAppM ``Quot #[mkApp (mkConst ``PairRel [.zero]) prod]
    let pairs := mkApp2 (mkConst ``Prod [.zero, .zero]) prod prod
    let other ← mkAppM ``Quot #[mkApp (mkConst ``Eq [.one]) pairs]
    expect (← Reify.termsInType expanded).isEmpty "a structural relation was treated as data"
    let nil := mkApp (mkConst ``List.nil [.zero]) α
    expect ((← Reify.termsInType nil) == #[nil]) "an ordinary value lost its data dependency"
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let fin := mkApp (mkConst ``Fin) n
      let indexed ← mkAppM ``Quot #[mkApp (mkConst ``PairRel [.zero]) fin]
      expect ((← Reify.termsInType indexed).contains n) "a quotient hid its carrier's term index"
    for expandedFirst in [false, true] do
      let check : ReifyM Unit := do
        let schema := Reify.reifyType (mkApp alias α)
        let actual := Reify.reifyType expanded
        let (schema, actual) ← if expandedFirst then do
          let actual ← actual
          pure (← schema, actual)
        else
          pure (← schema, ← actual)
        expect (schema.subst #[← Reify.reifyType prod] == actual) "inconsistent quotient schema"
        expect (actual == (← Reify.reifyType (mkApp alias prod))) "the quotient alias got a fresh sort"
        expect (actual != (← Reify.reifyType other)) "different quotient relations were identified"
        let sig := (← get).sig
        expect (← isDefEq (← sig.interpTy #[α, β] actual) expanded) "wrong quotient interpretation"
      discard <| (check.run { tyVars := #[α.fvarId!, β.fvarId!] }).run {}

-- When a type argument follows data, there may be no proper prefix with an
-- IR signature. Preserve the shared predicate so that x = y remains usable.
private class LateType (n : Nat) (α : Type) : Prop where
  holds : True

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x =>
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let predicate (a : Expr) := mkApp2 (mkConst ``LateType) a (mkConst ``Bool)
    let check : ReifyM Unit := do
      let .app p a ← Reify.reifyTerm (predicate x) | throwError "the data argument was hidden"
      let .app q b ← Reify.reifyTerm (predicate y) | throwError "the data argument was hidden"
      expect (p == q && a != b) "the predicate was specialized to its data argument"
    discard <| (check.run {}).run {}

/- A universe-polymorphic library lemma becomes a TF1 fact with a type
parameter; its constants keep their type parameters and instance arguments. -/
run_meta do
  let t ← translate #[{ name := ``ir_append_nil, statement := (← getConstInfo ``ir_append_nil).type }]
  expect t.rejected.isEmpty "the lemma was rejected"
  let fact := t.problem.facts[0]!
  expect (fact.tyParams.size == 1) "expected one type parameter"
  let output ← ok t.problem.toTPTPAuto
  expect (output.dialect == .tf1) s!"expected tf1, got {output.dialect}"
  expect (contains output.text "c0_hAppend: !>[T0: $tType, T1: $tType, T2: $tType]") output.text
  expect (contains output.text "(! [T0: $tType] : (! [X0: t0_List(T0)] :") output.text
  fails (t.problem.toTPTP .tf0) "type parameters in a monomorphic dialect"

  -- Interpreting the schematic body at `Nat` re-infers the universe level
  -- `u := 0` and gives a well-typed instance of the lemma.
  let instance_ ← t.problem.sig.interpTm #[mkConst ``Nat] #[] fact.body
  Meta.check instance_
  let expected ← instantiateForall (← getConstInfo ``ir_append_nil).type #[mkConst ``Nat]
  let expected := expected.instantiateLevelParams [`u] [Level.zero]
  expect (← isDefEq instance_ expected) "instantiation at Nat does not match the lemma"

/- A type that depends on a bound term variable is atomized together with the
smallest enclosing subformula that has an IR type. -/
run_meta do
  let statement ← Term.TermElabM.run' <| Term.elabTerm (← `(∀ n : Nat, ∀ x : Fin n, x.val < n)) none
  let t ← translateStatements #[(`fin, ← instantiateMVars statement)]
  expect t.rejected.isEmpty "dependent fact was rejected"
  match t.problem.facts[0]!.body with
  | .app (.builtin .all [_]) (.lam _ (.app (.const _ []) (.bvar 0))) => pure ()
  | body => throwError "unexpected IR body {repr body}"

/- Built-in connectives round-trip; `≠` is expressed as `¬ (· = ·)`. -/
run_meta do
  let statement ← Term.TermElabM.run' <|
    Term.elabTerm (← `(∃ x : Nat, (x ≠ 0 ↔ True) ∧ ¬ False ∨ (x = 1 → False))) none
  let t ← translateStatements #[(`connectives, ← instantiateMVars statement)]
  expect t.rejected.isEmpty "connectives were rejected"
  let output ← ok t.problem.toTPTPAuto
  expect (output.dialect == .tf0) s!"expected tf0, got {output.dialect}"
  expect (contains output.text "(? [X0: t0_Nat] : ((((~ (X0 = c0_ofNat)) <=> $true) & (~ $false)) | ((X0 = c1_ofNat) => $false))))") output.text

/- Lambdas and function-typed quantifiers need THF. A conditional whose
`Decidable` instance is synthesized again stays a built-in, which THF cannot
express yet. -/
run_meta do
  let lam ← Term.TermElabM.run' <|
    Term.elabTerm (← `(∀ f : Nat → Nat, (fun x => f x) = f)) none
  let cond ← Term.TermElabM.run' <|
    Term.elabTerm (← `((fun x : Nat => if x = 0 then 1 else x) = id)) none
  let t ← translateStatements #[(`lam, ← instantiateMVars lam)]
  let output ← ok t.problem.toTPTPAuto
  expect (output.dialect == .th0) s!"expected th0, got {output.dialect}"
  expect (contains output.text "(! [X0: (t0_Nat > t0_Nat)] : ((^ [X1: t0_Nat] : (X0 @ X1)) = X0))") output.text
  fails (t.problem.toTPTP .tf0) "non-sort type"
  let t ← translateStatements #[(`cond, ← instantiateMVars cond)]
  expect t.rejected.isEmpty "conditional was rejected"
  fails (t.problem.toTPTP .th0) "no conditional"

/- `=` and `≠` keep their polarity under existential quantifiers. -/
run_meta do
  let statement ← Term.TermElabM.run' <|
    Term.elabTerm (← `(∀ b : Nat, (∃ a : Nat, a + 1 = b) ∨ b ≠ 0)) none
  let t ← translateStatements #[(`polarity, ← instantiateMVars statement)]
  expect t.rejected.isEmpty "the statement was rejected"
  let output ← ok t.problem.toTPTPAuto
  expect (contains output.text "(? [X1: t0_Nat] : (c0_hAdd(") output.text
  expect (contains output.text "(~ (X0 = c") output.text

/- A conditional whose instance cannot be synthesized again round-trips as a
built-in up to its `Decidable` instance, which replay bridges
(`ite_eq_ite'`). -/
run_meta do
  withLocalDeclD `c (.sort .zero) fun c => do
    -- `Decidable c` through `¬¬c`: not found by instance synthesis, and not
    -- definitionally equal to `Classical.propDecidable c`.
    let classical := mkApp (mkConst ``Classical.propDecidable) c
    let notNot := mkApp2 (mkConst ``instDecidableNot) (mkNot c)
      (mkApp2 (mkConst ``instDecidableNot) c classical)
    let inst := mkApp4 (mkConst ``decidable_of_iff) c (mkNot (mkNot c))
      (mkApp (mkConst ``Classical.not_not) c) notNot
    Meta.check inst
    let one := mkNatLit 1
    let conditional := mkApp5 (mkConst ``ite [Level.one]) (mkConst ``Nat) c inst one (mkNatLit 2)
    let statement ← mkEq conditional one
    let t ← translateStatements #[(`opaque, statement)]
    expect t.rejected.isEmpty "conditional was rejected"
    let output ← ok (t.problem.toTPTP .tf0)
    expect (contains output.text "$ite(c0_c, c1_ofNat, c2_ofNat)") output.text

/- The checker rejects ill-typed terms. -/
run_meta do
  let sig : Signature := {
    tycons := #[{ name := "s", arity := 0, interp := { value := mkConst ``Nat } }]
    consts := #[{ name := "a", tyParams := 0, type := .con 0 [], interp := some { value := mkNatLit 0 } }] }
  let bad : Tm := Tm.mkAppN (.builtin .and []) #[.const 0 [], .builtin .true []]
  expect (sig.inferTm 0 [] bad matches .error _) "ill-typed conjunction was accepted"
  let good : Tm := Tm.mkAppN (.builtin .eq [.con 0 []]) #[.const 0 [], .const 0 []]
  expect ((← ok (sig.inferTm 0 [] good)) == .prop) "well-typed equation was rejected"

/- TF1 type arguments must be sorts at every occurrence, not just the first:
`List Prop` forces THF. -/
run_meta do
  let statement ← Term.TermElabM.run' <|
    Term.elabTerm (← `(∀ (α : Type) (xs : List α) (ys : List Prop), xs = xs ∧ ys = ys)) none
  let t ← translateStatements #[(`mixed, ← instantiateMVars statement)]
  expect t.rejected.isEmpty "mixed fact was rejected"
  fails (t.problem.toTPTP .tf1) "non-sort type"
  let output ← ok t.problem.toTPTPAuto
  expect (output.dialect == .th1) s!"expected th1, got {output.dialect}"
  expect (contains output.text "(t0_List @ $o)") output.text


/- FOOL: propositions as arguments and quantification over `Prop` stay in TF0. -/
run_meta do
  withLocalDeclD `f (← mkArrow (.sort .zero) (mkConst ``Nat)) fun f => do
    let statement ← withLocalDeclD `x (.sort .zero) fun x => do
      mkForallFVars #[x] (← mkEq (mkApp f x) (mkApp f (mkAnd x (mkConst ``True))))
    let t ← translateStatements #[(`fool, statement)]
    let output ← ok t.problem.toTPTPAuto
    expect (output.dialect == .tf0) s!"expected tf0, got {output.dialect}"
    expect (contains output.text "(! [X0: $o] : (c0_f(X0) = c0_f((X0 & $true))))") output.text


/- Higher-order conditionals: THF has no `$ite`, so rendering falls back to an
axiomatized `ite` constant (one ground pair of axioms per type in TH0), whose
axioms carry their proofs. -/
run_meta do
  let cond ← Term.TermElabM.run' <|
    Term.elabTerm (← `((fun x : Nat => if x = 0 then 1 else x) = id)) none
  let t ← translateStatements #[(`cond, ← instantiateMVars cond)]
  let (problem, output) ← renderProblem t.problem
  expect (output.dialect == .th0) s!"expected th0, got {output.dialect}"
  expect (contains output.text "_ite_0: ($o > (t0_Nat > (t0_Nat > t0_Nat)))") output.text
  expect (contains output.text "f1_ite_true, axiom") output.text
  expect (contains output.text "f2_ite_false, axiom") output.text
  for fact in problem.facts.extract 1 3 do
    let some proof := fact.proof? | throwError "IR test failed: {fact.name} has no proof"
    expect (← isDefEq (← inferType proof) fact.statement) s!"{fact.name} has a wrong proof"

/- A constant without a polymorphic signature (a structure projection with
dependent parameters) shares one function symbol across its applications: the
shortest prefix with an IR type (`@operation P Q`) becomes the atom. -/
structure IRRecord (P Q : Nat → Prop) where
  operation : Nat → Nat
  transfer : ∀ n, P n → Q (operation n)

run_meta do
  let statement ← Term.TermElabM.run' <| Term.elabTerm (← `(∀ (P Q : Nat → Prop)
      (r : IRRecord P Q) (n : Nat), Q (r.operation n) → ∀ m, Q (r.operation m))) none
  let statement ← instantiateMVars statement
  let t ← forallBoundedTelescope statement (some 4) fun xs body =>
    translateStatements #[(`projection, body)]
  let output ← ok t.problem.toTPTPAuto
  expect (contains output.text "c1_operation: ((t1_IRRecord * t0_Nat) > t0_Nat)") output.text
  expect (contains output.text "c1_operation(c2_2, c3_2)" && contains output.text "c1_operation(c2_2, X0)")
    output.text

-- Enrichment preserves the rendered assertion prefix, including the goal, for
-- both native and explicitly grounded problems. A bad extra between two useful
-- equations must leave neither an assertion nor its tentative symbols behind.
run_meta do
  let appendType := (← getConstInfo ``ir_append_nil).type
  let reverseType := (← getConstInfo ``List.reverse_reverse).type
  withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun xs => do
    let goal ← mkAppM ``List.append #[xs, mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)]
    let target ← mkEq goal xs
    let base ← translate #[
      { name := `goal, role := .negatedConjecture, statement := mkNot target },
      { name := `append, statement := appendType, proof? := some (mkConst ``ir_append_nil [.param `u]) }]
    let grounded ← base.problem.monomorphize []
    let variants : List (Problem × List Dialect) :=
      [(base.problem, [.tf1, .th1]), (grounded, [.tf0, .th0])]
    for (problem, dialects) in variants do
      let reverse : Source := {
        name := `reverse
        statement := reverseType
        proof? := some (mkConst ``List.reverse_reverse [.param `u]) }
      let conflict := { name := `invalid, statement := mkConst ``List [.zero] : Source }
      let groundReverse ← mkAppM ``List.reverse_reverse #[xs]
      let groundReverse : Source := {
        name := `ground_reverse
        statement := ← inferType groundReverse
        proof? := some groundReverse }
      let sources := if problem.facts.any (!·.tyParams.isEmpty) then #[reverse, conflict, groundReverse]
        else #[groundReverse, conflict]
      let enriched ← ({ base with problem }).enrich sources
      expect (enriched.rejected.map (·.1) == #[`invalid]) "wrong rejected alignment sources"
      expect (enriched.problem.facts.size == problem.facts.size + sources.size - 1)
        "an alignment source displaced an existing assertion"
      for dialect in dialects do
        let before ← ok (problem.toTPTP dialect)
        let after ← ok (enriched.problem.toTPTP dialect)
        let assertions (output : Output) := (output.text.splitOn "\n").filter fun line =>
          output.facts.any fun (name, _) => line.startsWith s!"{dialect.keyword}({name},"
        expect ((assertions after).take before.facts.size == assertions before)
          s!"alignment changed {dialect} assertions already checked against Lean"
        expect (after.facts.size == enriched.problem.facts.size) "rendering omitted a useful alignment fact"

-- A universe-general equation can widen an existing opaque quotient sort when
-- both are reified together. Enrichment must retain the concrete interpretation
-- and assign a fresh sort to the equation instead.
private def alignmentQuotient (level : Level) : Expr :=
  let unitType := mkConst ``PUnit [level]
  mkApp2 (mkConst ``Quot [level]) unitType
    (mkLambda `a .default unitType (mkLambda `b .default unitType
      (mkApp3 (mkConst ``Eq [level]) unitType (.bvar 1) (.bvar 0))))

run_meta do
  let concrete := alignmentQuotient Level.one
  let general := alignmentQuotient (.param `_ir_u0)
  let statement (domain : Expr) := withLocalDeclD `a domain fun a => do
    mkForallFVars #[a] (← mkEq a a)
  let prove (domain : Expr) := withLocalDeclD `a domain fun a => do
    mkLambdaFVars #[a] (← mkEqRefl a)
  let baseSource : Source := {
    name := `concrete
    statement := ← statement concrete
    proof? := some (← prove concrete) }
  let extra : Source := {
    name := `general
    statement := ← statement general
    proof? := some (← prove general) }
  let base ← translateInOrder #[baseSource]
  let concurrent ← translateInOrder #[baseSource, extra] {} [`_ir_u0]
  let enriched ← base.enrich #[extra] {} [`_ir_u0]
  let empty ← translateInOrder #[]
  let batch ← empty.enrich #[baseSource, extra] {} [`_ir_u0]
  expect (batch.rejected.isEmpty && batch.problem.sig.tycons.size == 2 &&
      batch.problem.sig.tycons[0]!.interp.value == base.problem.sig.tycons[0]!.interp.value)
    "a later extra changed a sort introduced by an earlier extra"
  expect (concurrent.problem.sig.tycons[0]!.interp.value != base.problem.sig.tycons[0]!.interp.value)
    "control failed to exercise reifier widening"
  expect (enriched.rejected.isEmpty && enriched.problem.sig.tycons.size == 2)
    "general alignment equation was lost instead of receiving a fresh sort"
  expect (enriched.problem.sig.tycons[0]!.interp.value == base.problem.sig.tycons[0]!.interp.value)
    "alignment changed an existing quotient sort's Lean meaning"
  let before ← ok (base.problem.toTPTP .tf0)
  let after ← ok (enriched.problem.toTPTP .tf0)
  expect ((before.text.splitOn "\n").find? (·.startsWith "tff(f0_") ==
      (after.text.splitOn "\n").find? (·.startsWith "tff(f0_"))
    "the forced collision changed a rendered base assertion"
