import VampireHammer.IR

/-! Decoding of recorded Vampire proofs into the IR, without running Vampire.
The fixtures are Vampire's output for the problems built below; the problems
must render with the same names for the fixtures to stay valid. -/

open Lean Meta Elab VampireHammer VampireHammer.IR VampireHammer.IR.Proof

private def expect (condition : Bool) (message : String) : MetaM Unit :=
  unless condition do throwError "IR proof test failed: {message}"

private def contains (text part : String) : Bool := (text.splitOn part).length > 1

/-- error: vampire: prover process failed: false exited with code 1 -/
#guard_msgs in
run_meta do
  discard <| runVampire "false" ""

private def elabProp (stx : TermElabM Syntax) : MetaM Expr := do
  Term.TermElabM.run' do instantiateMVars (← Term.elabTerm (← stx) none)

/-- Translate, render and decode `stdout`, returning the problem as well. -/
private def decodeFixture (sources : Array Source) (stdout : String) :
    MetaM (Problem × Output × Except String DecodedProof) := do
  let t ← translate sources
  expect t.rejected.isEmpty "a source was rejected"
  let output ← match t.problem.toTPTPAuto with
    | .ok output => pure output
    | .error e => throwError "IR proof test failed: {e}"
  return (t.problem, output, ← decodeProof t.problem output stdout)

private def ok (result : Except String α) : MetaM α :=
  match result with
  | .ok value => pure value
  | .error e => throwError "IR proof test failed: {e}"

theorem ir_cons_of_ne_nil {α : Type u} (xs : List α) (h : xs ≠ []) : ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => exact ⟨y, ys, rfl⟩

/-- Vampire's proof for `ir_cons_of_ne_nil` used at `Nat` (TF1). -/
private def tf1Proof : String := r#"
% SZS output start Proof for tmp
tff(type_def_5, type, t0_List: $tType > $tType).
tff(type_def_6, type, t1_Nat: $tType).
tff(func_def_0, type, c0_nil: !>[X0: $tType]:(t0_List(X0))).
tff(func_def_1, type, c1_cons: !>[X0: $tType]:((X0 * t0_List(X0)) > t0_List(X0))).
tff(func_def_2, type, sK0: !>[X0: $tType]:((t0_List(X0)) > X0)).
tff(func_def_3, type, sK1: !>[X0: $tType]:((t0_List(X0)) > t0_List(X0))).
tff(func_def_4, type, sK2: t0_List(t1_Nat)).
tff(f1,axiom,(
  ! [X0 : $tType] : ! [X1 : t0_List(X0)] : (X1 != c0_nil(X0) => ? [X2 : X0] : ? [X3 : t0_List(X0)] : X1 = c1_cons(X0,X2,X3))),
  file('problem.p','f0_ir_cons_of_ne_nil')).
tff(f2,negated_conjecture,(
  ~ ! [X0 : t0_List(t1_Nat)] : (X0 != c0_nil(t1_Nat) => ? [X1 : t1_Nat] : ? [X2 : t0_List(t1_Nat)] : X0 = c1_cons(t1_Nat,X1,X2))),
  file('problem.p','f1_goal')).
tff(f3,plain,(
  ! [X0 : $tType,X1 : t0_List(X0)] : (X1 != c0_nil(X0) => ? [X2 : X0,X3 : t0_List(X0)] : X1 = c1_cons(X0,X2,X3))),
  inference(flattening,[],[f1])).
tff(f4,plain,(
  ~ ! [X0 : t0_List(t1_Nat)] : (X0 != c0_nil(t1_Nat) => ? [X1 : t1_Nat,X2 : t0_List(t1_Nat)] : X0 = c1_cons(t1_Nat,X1,X2))),
  inference(flattening,[],[f2])).
tff(f5,plain,(
  ! [X0 : $tType,X1 : t0_List(X0)] : (? [X2 : X0,X3 : t0_List(X0)] : X1 = c1_cons(X0,X2,X3) | c0_nil(X0) = X1)),
  inference(ennf_transformation,[],[f3])).
tff(f6,plain,(
  ? [X0 : t0_List(t1_Nat)] : (! [X1 : t1_Nat,X2 : t0_List(t1_Nat)] : c1_cons(t1_Nat,X1,X2) != X0 & X0 != c0_nil(t1_Nat))),
  inference(ennf_transformation,[],[f4])).
tff(f7,plain,(
  ! [X0 : $tType,X1 : t0_List(X0)] : (c1_cons(X0,sK0(X0,X1),sK1(X0,X1)) = X1 | c0_nil(X0) = X1)),
  inference(skolemize,[status(esa),new_symbols(skolem,[sK0,sK1]),skolemize(X2,sK0(X0,X1)),skolemize(X3,sK1(X0,X1))],[f5])).
tff(f8,plain,(
  ! [X1 : t1_Nat,X2 : t0_List(t1_Nat)] : c1_cons(t1_Nat,X1,X2) != sK2 & c0_nil(t1_Nat) != sK2),
  inference(skolemize,[status(esa),new_symbols(skolem,[sK2]),skolemize(X0,sK2)],[f6])).
tff(f9,plain,(
  ( ! [X0 : $tType,X1 : t0_List(X0)] : (c1_cons(X0,sK0(X0,X1),sK1(X0,X1)) = X1 | c0_nil(X0) = X1) )),
  inference(cnf_transformation,[binder_mapping([b(X0,X0),b(X1,X1)]),literal_permutation([0,1]),swapped_equalities([])],[f7])).
tff(f10,plain,(
  c0_nil(t1_Nat) != sK2),
  inference(cnf_transformation,[],[f8])).
tff(f11,plain,(
  ( ! [X2 : t0_List(t1_Nat),X1 : t1_Nat] : (c1_cons(t1_Nat,X1,X2) != sK2) )),
  inference(cnf_transformation,[cnf_projection([0]),binder_mapping([b(X1,X1),b(X2,X2)]),literal_permutation([0]),swapped_equalities([])],[f8])).
tff(f12,plain,(
  ( ! [X0 : t0_List(t1_Nat)] : (sK2 != X0 | c0_nil(t1_Nat) = X0) )),
  inference(superposition,[unifier([subs(f11,[b(X2,sK1(t1_Nat,X0)),b(X1,sK0(t1_Nat,X0))]),subs(f9,[b(X0,t1_Nat),b(X1,X0)])]),rewrite([equality(literal(f9,0)),from(c1_cons(t1_Nat,sK0(t1_Nat,X0),sK1(t1_Nat,X0))),to(X0)]),rewritten_literal(literal(f11,0))],[f11,f9])).
tff(f13,plain,(
  c0_nil(t1_Nat) = sK2),
  inference(equality_resolution,[unifier([subs(f12,[b(X0,sK2)])])],[f12])).
tff(f14,plain,(
  $false),
  inference(forward_subsumption_resolution,[unifier([subs(f10,[])]),removed_literals(literal(f13,0))],[f13,f10])).
% SZS output end Proof for tmp
"#

private def tf1Sources : MetaM (Array Source) := do
  let goal ← elabProp `(∀ zs : List Nat, zs ≠ [] → ∃ y ys, zs = y :: ys)
  return #[{ name := ``ir_cons_of_ne_nil, statement := (← getConstInfo ``ir_cons_of_ne_nil).type },
    { name := `goal, role := .negatedConjecture, statement := mkNot goal }]

/- TF1: Skolem functions of a polymorphic fact are polymorphic, steps have
type parameters, input steps restate their facts, and every step interprets
to a well-typed Lean proposition. -/
run_meta do
  let (problem, output, result) ← decodeFixture (← tf1Sources) tf1Proof
  expect (output.dialect == .tf1) s!"expected tf1, got {output.dialect}"
  let proof ← ok result
  proof.validate problem
  let names := proof.symbols.map (·.name)
  expect (names == #["sK0", "sK1", "sK2"]) s!"unexpected prover symbols {names}"
  expect (proof.symbols.all (·.kind? == some "skolem")) "Skolem symbols lack their kind"
  let sK0 := proof.sig.consts[proof.symbols[0]!.const]!
  expect (sK0.tyParams == 1 && sK0.interp.isNone) "sK0 should be an uninterpreted polymorphic symbol"
  let f7 := (proof.steps.find? (·.name == "f7")).get!
  expect (f7.tyParams.size == 1 && f7.binders.map (·.1) == #["X1"]) "f7 has the wrong prefix"
  expect (f7.inference?.map (·.rule) == some "skolemize") "f7 lost its inference"
  expect ((proof.steps.filter (·.fact?.isSome)).size == 2) "input steps were not linked to facts"
  expect (proof.steps.back!.formula == .builtin .false []) "the proof does not end in $false"
  -- Parents come first.
  for (step, i) in proof.steps.zipIdx do
    for parent in step.parents do
      expect ((proof.steps.extract 0 i).any (·.name == parent)) s!"{parent} after its child {step.name}"

/- Unknown names and misplaced type quantifiers are rejected. -/
run_meta do
  let (_, _, result) ← decodeFixture (← tf1Sources) (tf1Proof.replace "c1_cons(t1_Nat,X1,X2) != sK2" "c9_cons(t1_Nat,X1,X2) != sK2")
  match result with
  | .ok _ => throwError "IR proof test failed: an unknown symbol was accepted"
  | .error e => expect (contains e "unknown symbol `c9_cons`") e
  let nested := tf1Proof.replace "tff(f13,plain,(\n  c0_nil(t1_Nat) = sK2)"
    "tff(f13,plain,(\n  ? [Y : t1_Nat] : ! [T : $tType] : c0_nil(t1_Nat) = sK2)"
  let (_, _, result) ← decodeFixture (← tf1Sources) nested
  match result with
  | .ok _ => throwError "IR proof test failed: a nested type quantifier was accepted"
  | .error e => expect (contains e "prenex") e

/-- Vampire's proof of a higher-order goal (TH0) with lambdas. -/
private def th0Proof : String := r#"
% SZS output start Proof for tmp
thf(type_def_5, type, t0_Nat: $tType).
thf(func_def_1, type, sK0: (t0_Nat > t0_Nat)).
thf(func_def_2, type, sK1: ((t0_Nat > t0_Nat) > t0_Nat)).
thf(func_def_3, type, db0: !>[X0: $tType]:(X0)).
thf(func_def_4, type, vLAM: !>[X0: $tType, X1: $tType]:((X1) > (X0 > X1))).
thf(f2,negated_conjecture,(
  ~ ! [X0 : (t0_Nat > t0_Nat)] : ? [X1 : (t0_Nat > t0_Nat)] : ! [X2 : t0_Nat] : (((X1 @ X2)) = ((X0 @ X2)))),
  file('problem.p','f1_goal')).
thf(f4,plain,(
  ? [X0 : (t0_Nat > t0_Nat)] : ! [X1 : (t0_Nat > t0_Nat)] : ? [X2 : t0_Nat] : (((X1 @ X2)) != ((X0 @ X2)))),
  inference(ennf_transformation,[],[f2])).
thf(f5,plain,(
  ! [X1 : (t0_Nat > t0_Nat)] : (((X1 @ (sK1 @ X1))) != ((sK0 @ (sK1 @ X1))))),
  inference(skolemize,[status(esa),new_symbols(skolem,[sK0,sK1]),skolemize(X0,sK0),skolemize(X2,sK1(X1))],[f4])).
thf(f7,plain,(
  ( ! [X1 : (t0_Nat > t0_Nat)] : ((((X1 @ (sK1 @ X1))) != ((sK0 @ (sK1 @ X1))))) )),
  inference(cnf_transformation,[binder_mapping([b(X1,X1)]),literal_permutation([0]),swapped_equalities([])],[f5])).
thf(f8,plain,(
  (sK0 != (^[Y0 : t0_Nat]: (sK0 @ ((^[Y1 : t0_Nat]: (Y1)) @ Y0))))),
  inference(equality_resolution,[unifier([subs(f7,[b(X1,$thf((^[Y0 : t0_Nat]: (sK0 @ ((^[Y1 : t0_Nat]: (Y1)) @ Y0)))))])])],[f7])).
thf(f11,plain,(
  (sK0 != sK0)),
  inference('beta-eta_normalization',[],[f8])).
thf(f12,plain,(
  $false),
  inference(trivial_inequality_removal,[],[f11])).
% SZS output end Proof for tmp
"#

/- TH0: lambdas, higher-order Skolem functions and Vampire's internal
polymorphic symbols (`db0`, `vLAM`). -/
run_meta do
  let h ← elabProp `(∀ (f : Nat → Nat) (x : Nat), (fun y => f y) x = f x)
  let goal ← elabProp `(∀ (g : Nat → Nat), ∃ k : Nat → Nat, ∀ x, k x = g x)
  let (problem, output, result) ← decodeFixture
    #[{ name := `h, statement := h }, { name := `goal, role := .negatedConjecture, statement := mkNot goal }]
    th0Proof
  expect (output.dialect == .th0) s!"expected th0, got {output.dialect}"
  let proof ← ok result
  proof.validate problem
  let names := proof.symbols.map (·.name)
  expect (names == #["sK0", "sK1", "db0", "vLAM"]) s!"unexpected prover symbols {names}"
  let vLAM := proof.sig.consts[proof.symbols[3]!.const]!
  expect (vLAM.tyParams == 2 && proof.symbols[3]!.kind?.isNone) "vLAM should be polymorphic and kindless"
  let f8 := (proof.steps.find? (·.name == "f8")).get!
  let rec hasLam : Tm → Bool
    | .lam .. => true
    | .app f a => hasLam f || hasLam a
    | _ => false
  expect (hasLam f8.formula) "f8 lost its lambda"

/-! ## Replay of the recorded proofs

Each replay is added to the environment as a theorem, so the kernel checks the
reconstructed proof. -/

/-- Close `goal` from a refutation of `¬ goal` and add it as a theorem. -/
private def replayAsTheorem (name : Name) (goal : Expr) (sources : Expr → Array Source)
    (stdout : String) : MetaM Unit := do
  withLocalDeclD `negatedGoal (mkNot goal) fun h => do
    let (problem, output, result) ← decodeFixture (sources h) stdout
    let proof ← ok result
    let falseProof ← Replay.replay problem output proof
    let value ← instantiateMVars
      (mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] falseProof))
    addDecl (.thmDecl { name, levelParams := [], type := goal, value })

/- TF1: polymorphic Skolem functions over nonempty type parameters, and a
universe-polymorphic source lemma instantiated at `Type`. -/
run_meta do
  let goal ← elabProp `(∀ zs : List Nat, zs ≠ [] → ∃ y ys, zs = y :: ys)
  let lemma := (← getConstInfo ``ir_cons_of_ne_nil)
  replayAsTheorem `irReplayTf1 goal (fun h =>
    #[{ name := ``ir_cons_of_ne_nil, statement := lemma.type,
        proof? := some (.const ``ir_cons_of_ne_nil (lemma.levelParams.map .param)) },
      { name := `goal, role := .negatedConjecture, statement := mkNot goal, proof? := some h }])
    tf1Proof

/- TH0: higher-order Skolem functions and a lambda in a unifier. -/
run_meta do
  let h ← elabProp `(∀ (f : Nat → Nat) (x : Nat), (fun y => f y) x = f x)
  let goal ← elabProp `(∀ (g : Nat → Nat), ∃ k : Nat → Nat, ∀ x, k x = g x)
  let hProof ← Term.TermElabM.run' do
    instantiateMVars (← Term.elabTerm (← `(fun (f : Nat → Nat) (x : Nat) => rfl)) (some h))
  replayAsTheorem `irReplayTh0 goal (fun neg =>
    #[{ name := `h, statement := h, proof? := some hProof },
      { name := `goal, role := .negatedConjecture, statement := mkNot goal, proof? := some neg }])
    th0Proof

/-- info: 'irReplayTf1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms irReplayTf1


/-! ## AVATAR

A recorded AVATAR proof: undeclared split atoms, quantified A-clauses printed as
`(! [X] : C) | ~spl`, and the untyped `cnf` SAT trail, which decoding collapses
into the final `avatar_sat_refutation` step. -/

private def avatarProof : String := r#"
% SZS output start Proof for tmp
tff(type_def_5, type, t0_2: $tType).
tff(func_def_0, type, c2_2: t0_2).
tff(func_def_1, type, c4_2: t0_2).
tff(pred_def_1, type, c0_2: t0_2 > $o).
tff(pred_def_2, type, c1_2: t0_2 > $o).
tff(f1,axiom,(
  ! [X0 : t0_2] : c0_2(X0) | ! [X0 : t0_2] : c1_2(X0)),
  file('problem.p','f0_0')).
tff(f2,axiom,(
  ~c0_2(c2_2) | c3_2),
  file('problem.p','f1_0')).
tff(f3,axiom,(
  ~c1_2(c4_2) | c3_2),
  file('problem.p','f2_0')).
tff(f4,negated_conjecture,(
  ~c3_2),
  file('problem.p','f3_goal')).
tff(f5,plain,(
  ! [X0 : t0_2] : c0_2(X0) | ! [X1 : t0_2] : c1_2(X1)),
  inference(rectify,[],[f1])).
tff(f6,plain,(
  ( ! [X0 : t0_2,X1 : t0_2] : (c0_2(X0) | c1_2(X1)) )),
  inference(cnf_transformation,[],[f5])).
tff(f7,plain,(
  ~c0_2(c2_2) | c3_2),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0,1]),swapped_equalities([])],[f2])).
tff(f8,plain,(
  ~c1_2(c4_2) | c3_2),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0,1]),swapped_equalities([])],[f3])).
tff(f9,plain,(
  ~c3_2),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0]),swapped_equalities([])],[f4])).
tff(f10,plain,(
  ~c1_2(c4_2)),
  inference(forward_subsumption_resolution,[unifier([subs(f9,[])]),removed_literals(literal(f8,1))],[f8,f9])).
tff(f11,plain,(
  ~c0_2(c2_2)),
  inference(forward_subsumption_resolution,[unifier([subs(f9,[])]),removed_literals(literal(f7,1))],[f7,f9])).
tff(f13,definition,(
  spl0_1 <=> ! [X1 : t0_2] : c1_2(X1)),
  introduced(definition,[new_symbols(definition,[spl0_1])],[avatar_definition])).
tff(f14,plain,(
  ( ! [X1 : t0_2] : (c1_2(X1)) ) | ~spl0_1),
  inference(avatar_component_clause,[],[f13])).
tff(f16,definition,(
  spl0_2 <=> ! [X0 : t0_2] : c0_2(X0)),
  introduced(definition,[new_symbols(definition,[spl0_2])],[avatar_definition])).
tff(f17,plain,(
  ( ! [X0 : t0_2] : (c0_2(X0)) ) | ~spl0_2),
  inference(avatar_component_clause,[],[f16])).
tff(f18,plain,(
  spl0_1 | spl0_2),
  inference(avatar_split_clause,[post_rewrite_instantiation([b(X0,arg(f16,X0)),b(X1,arg(f13,X1))])],[f6,f16,f13])).
tff(f19,plain,(
  $false | ~spl0_2),
  inference(resolution,[unifier([subs(f17,[b(X0,c2_2)]),subs(f11,[])]),resolved_literals([literal(f17,0),literal(f11,0)])],[f17,f11])).
tff(f20,plain,(
  ~spl0_2),
  inference(avatar_contradiction_clause,[],[f19])).
tff(f21,plain,(
  $false | ~spl0_1),
  inference(resolution,[unifier([subs(f14,[b(X1,c4_2)]),subs(f10,[])]),resolved_literals([literal(f14,0),literal(f10,0)])],[f14,f10])).
tff(f22,plain,(
  ~spl0_1),
  inference(avatar_contradiction_clause,[],[f21])).
cnf(s1, plain, spl0_1 | spl0_2, inference(sat_conversion,[],[f18])).
cnf(s2, plain, ~spl0_2, inference(sat_conversion,[],[f20])).
cnf(s3, plain, ~spl0_1, inference(sat_conversion,[],[f22])).
cnf(s4, plain, $false, inference(rat,[],[s1,s2,s3])).
tff(f23,plain,(
  $false),
  inference(avatar_sat_refutation,[],[s4])).
% SZS output end Proof for tmp
"#

run_meta do
  let statement ← elabProp `(∀ {S : Type} (p q : S → Prop) (r : Prop) (a b : S),
      ((∀ x, p x) ∨ (∀ y, q y)) → (¬ p a ∨ r) → (¬ q b ∨ r) → r)
  let value ← forallTelescope statement fun xs goal => do
    withLocalDeclD `negatedGoal (mkNot goal) fun h => do
      let hyps := xs.extract 6 9
      let mut sources : Array Source := #[]
      for hyp in hyps do
        sources := sources.push { name := ← hyp.fvarId!.getUserName, statement := ← inferType hyp,
                                  proof? := some hyp }
      sources := sources.push
        { name := `goal, role := .negatedConjecture, statement := mkNot goal, proof? := some h }
      let (problem, output, result) ← decodeFixture sources avatarProof
      let proof ← ok result
      proof.validate problem
      let atoms := proof.symbols.filter (·.rule? == some "avatar_definition")
      expect (atoms.map (·.name) == #["spl0_1", "spl0_2"]) s!"unexpected split atoms {atoms.map (·.name)}"
      let some final := proof.steps.find? (·.satTrail?.isSome)
        | throwError "IR proof test failed: the SAT trail was not collapsed"
      expect (proof.steps.all fun step => !step.name.startsWith "s") "SAT nodes remain in the DAG"
      expect (final.satTrail?.any (·.nodes.size == 4)) "the SAT trail lost nodes"
      let components := proof.steps.filter (·.inference?.any (·.rule == "avatar_component_clause"))
      expect (components.all (·.binders.size == 1)) "a quantified A-clause was not normalized"
      let definitions := proof.steps.filter (·.inference?.any (·.rule == "avatar_definition"))
      expect (definitions.all (·.componentBinders.size == 1)) "component binders are missing"
      let falseProof ← Replay.replay problem output proof
      let closed := mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] falseProof)
      mkLambdaFVars xs closed
  addDecl (.thmDecl { name := `irReplayAvatar, levelParams := [], type := statement,
                      value := ← instantiateMVars value })


/-! ## FOOL

A recorded proof with propositions as data: formula definitions
(`fool_formula_definition`), FOOL elimination, the exhaustiveness axiom, and
the bare `$true`/`$false` Vampire prints in unifiers (`b(X0,$false)`). -/

private def foolProof : String := r#"
% SZS output start Proof for tmp
tff(type_def_5, type, t0_2: $tType).
tff(func_def_0, type, c0_2: t0_2 > t0_2).
tff(func_def_1, type, c1_2: $o > t0_2).
tff(func_def_2, type, c3_2: t0_2).
tff(func_def_5, type, bG0: $o > $o).
tff(func_def_6, type, bG1: $o).
tff(func_def_7, type, bG2: $o).
tff(pred_def_1, type, c2_2: t0_2 > $o).
tff(f1,axiom,(
  ! [X0 : $o] : c0_2(c1_2(X0)) = c1_2(~X0)),
  file('problem.p','f0_0')).
tff(f2,axiom,(
  c1_2(c2_2(c3_2) & c2_2(c3_2)) = c3_2),
  file('problem.p','f1_0')).
tff(f3,negated_conjecture,(
  c0_2(c3_2) != c1_2(~(c2_2(c3_2) & c2_2(c3_2)))),
  file('problem.p','f2_goal')).
tff(f4,plain,(
  ! [X0 : $o] : c0_2(c1_2(X0)) = c1_2(~X0)),
  inference(rectify,[],[f1])).
tff(f5,definition,(
  ! [X0 : $o] : (~ ($true = X0) <=> ($true = bG0(X0)))),
  introduced(definition,[new_symbols(definition,[bG0])],[fool_formula_definition])).
tff(f6,plain,(
  ! [X0 : $o] : c0_2(c1_2(X0)) = c1_2(bG0(X0))),
  inference(fool_elimination,[],[f4,f5])).
tff(f7,plain,(
  c1_2(c2_2(c3_2) & c2_2(c3_2)) = c3_2),
  inference(rectify,[],[f2])).
tff(f8,definition,(
  (c2_2(c3_2) & c2_2(c3_2)) <=> ($true = bG1)),
  introduced(definition,[new_symbols(definition,[bG1])],[fool_formula_definition])).
tff(f9,plain,(
  c3_2 = c1_2(bG1)),
  inference(fool_elimination,[],[f7,f8])).
tff(f10,plain,(
  c0_2(c3_2) != c1_2(~(c2_2(c3_2) & c2_2(c3_2)))),
  inference(rectify,[],[f3])).
tff(f11,definition,(
  ~(c2_2(c3_2) & c2_2(c3_2)) <=> ($true = bG2)),
  introduced(definition,[new_symbols(definition,[bG2])],[fool_formula_definition])).
tff(f12,plain,(
  c0_2(c3_2) != c1_2(bG2)),
  inference(fool_elimination,[],[f10,f11])).
tff(f13,plain,(
  ! [X0 : $o] : (($true != X0) <=> ($true = bG0(X0)))),
  inference(flattening,[],[f5])).
tff(f14,plain,(
  (~c2_2(c3_2) | ~c2_2(c3_2)) <=> ($true = bG2)),
  inference(ennf_transformation,[],[f11])).
tff(f15,plain,(
  ((~c2_2(c3_2) | ~c2_2(c3_2)) | ($true != bG2)) & (($true = bG2) | (c2_2(c3_2) & c2_2(c3_2)))),
  inference(nnf_transformation,[],[f14])).
tff(f16,plain,(
  (~c2_2(c3_2) | ~c2_2(c3_2) | ($true != bG2)) & (($true = bG2) | (c2_2(c3_2) & c2_2(c3_2)))),
  inference(flattening,[],[f15])).
tff(f17,plain,(
  ((c2_2(c3_2) & c2_2(c3_2)) | ($true != bG1)) & (($true = bG1) | (~c2_2(c3_2) | ~c2_2(c3_2)))),
  inference(nnf_transformation,[],[f8])).
tff(f18,plain,(
  ((c2_2(c3_2) & c2_2(c3_2)) | ($true != bG1)) & (($true = bG1) | ~c2_2(c3_2) | ~c2_2(c3_2))),
  inference(flattening,[],[f17])).
tff(f19,plain,(
  ! [X0 : $o] : ((($true != X0) | ($true != bG0(X0))) & (($true = bG0(X0)) | ($true = X0)))),
  inference(nnf_transformation,[],[f13])).
tff(f21,plain,(
  ($true = bG2) | c2_2(c3_2)),
  inference(cnf_transformation,[],[f16])).
tff(f22,plain,(
  ~c2_2(c3_2) | ~c2_2(c3_2) | ($true != bG2)),
  inference(cnf_transformation,[],[f16])).
tff(f23,plain,(
  ($true = bG1) | ~c2_2(c3_2) | ~c2_2(c3_2)),
  inference(cnf_transformation,[],[f18])).
tff(f25,plain,(
  c2_2(c3_2) | ($true != bG1)),
  inference(cnf_transformation,[],[f18])).
tff(f26,plain,(
  ( ! [X0 : $o] : (($true = bG0(X0)) | ($true = X0)) )),
  inference(cnf_transformation,[],[f19])).
tff(f27,plain,(
  ( ! [X0 : $o] : (($true != X0) | ($true != bG0(X0))) )),
  inference(cnf_transformation,[],[f19])).
tff(f28,plain,(
  ( ! [X0 : $o] : (c0_2(c1_2(X0)) = c1_2(bG0(X0))) )),
  inference(cnf_transformation,[binder_mapping([b(X0,X0)]),literal_permutation([0]),swapped_equalities([])],[f6])).
tff(f29,plain,(
  c3_2 = c1_2(bG1)),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0]),swapped_equalities([])],[f9])).
tff(f30,plain,(
  c0_2(c3_2) != c1_2(bG2)),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0]),swapped_equalities([])],[f12])).
tff(f32,axiom,(
  ( ! [X0 : $o] : (($true = X0) | ($false = X0)) )),
  introduced(theory,[fool_exhaustiveness_axiom],[])).
tff(f33,plain,(
  ($true != bG0($true))),
  inference(equality_resolution,[unifier([subs(f27,[b(X0,$true)])])],[f27])).
tff(f34,plain,(
  ($true = bG1) | ~c2_2(c3_2)),
  inference(duplicate_literal_removal,[],[f23])).
tff(f35,plain,(
  ~c2_2(c3_2) | ($true != bG2)),
  inference(duplicate_literal_removal,[],[f22])).
tff(f37,definition,(
  spl3_1 <=> c2_2(c3_2)),
  introduced(definition,[new_symbols(definition,[spl3_1])],[avatar_definition])).
tff(f41,definition,(
  spl3_2 <=> ($true = bG1)),
  introduced(definition,[new_symbols(definition,[spl3_2])],[avatar_definition])).
tff(f42,plain,(
  ($true != bG1) | spl3_2),
  inference(avatar_component_clause,[],[f41])).
tff(f43,plain,(
  ($true = bG1) | ~spl3_2),
  inference(avatar_component_clause,[],[f41])).
tff(f44,plain,(
  ~spl3_1 | spl3_2),
  inference(avatar_split_clause,[],[f34,f41,f37])).
tff(f46,plain,(
  ~spl3_2 | spl3_1),
  inference(avatar_split_clause,[],[f25,f37,f41])).
tff(f48,definition,(
  spl3_3 <=> ($true = bG2)),
  introduced(definition,[new_symbols(definition,[spl3_3])],[avatar_definition])).
tff(f49,plain,(
  ($true != bG2) | spl3_3),
  inference(avatar_component_clause,[],[f48])).
tff(f50,plain,(
  ($true = bG2) | ~spl3_3),
  inference(avatar_component_clause,[],[f48])).
tff(f52,plain,(
  spl3_1 | spl3_3),
  inference(avatar_split_clause,[],[f21,f48,f37])).
tff(f53,plain,(
  ~spl3_3 | ~spl3_1),
  inference(avatar_split_clause,[],[f35,f37,f48])).
tff(f57,plain,(
  ($true != $true) | ($false = bG0($true))),
  inference(superposition,[unifier([subs(f33,[]),subs(f32,[b(X0,bG0($true))])]),rewrite([equality(literal(f32,0)),from(bG0($true)),to($true)]),rewritten_literal(literal(f33,0))],[f33,f32])).
tff(f59,plain,(
  ($true != $true) | (bG1 = $false) | spl3_2),
  inference(superposition,[unifier([subs(f42,[]),subs(f32,[b(X0,bG1)])]),rewrite([equality(literal(f32,0)),from(bG1),to($true)]),rewritten_literal(literal(f42,0))],[f42,f32])).
tff(f61,plain,(
  (bG1 = $false) | spl3_2),
  inference(trivial_inequality_removal,[],[f59])).
tff(f62,plain,(
  ($false = bG0($true))),
  inference(trivial_inequality_removal,[],[f57])).
tff(f71,plain,(
  c0_2(c3_2) = c1_2(bG0(bG1))),
  inference(superposition,[unifier([subs(f28,[b(X0,bG1)]),subs(f29,[])]),rewrite([equality(literal(f29,0)),from(c1_2(bG1)),to(c3_2)]),rewritten_literal(literal(f28,0))],[f28,f29])).
tff(f72,plain,(
  c0_2(c3_2) = c1_2(bG0($false)) | spl3_2),
  inference(forward_demodulation,[unifier([subs(f71,[]),subs(f61,[])]),rewritten_literal(literal(f71,0))],[f71,f61])).
tff(f74,plain,(
  c0_2(c3_2) = c1_2($true) | ($true = $false) | spl3_2),
  inference(superposition,[unifier([subs(f72,[]),subs(f26,[b(X0,$false)])]),rewrite([equality(literal(f26,0)),from(bG0($false)),to($true)]),rewritten_literal(literal(f72,0))],[f72,f26])).
tff(f77,plain,(
  c0_2(c3_2) = c1_2($true) | spl3_2),
  inference(trivial_inequality_removal,[],[f74])).
tff(f83,definition,(
  spl3_5 <=> c0_2(c3_2) = c1_2($true)),
  introduced(definition,[new_symbols(definition,[spl3_5])],[avatar_definition])).
tff(f85,plain,(
  c0_2(c3_2) = c1_2($true) | ~spl3_5),
  inference(avatar_component_clause,[],[f83])).
tff(f87,plain,(
  spl3_5 | spl3_2),
  inference(avatar_split_clause,[],[f77,f41,f83])).
tff(f88,plain,(
  c1_2(bG2) != c1_2($true) | ~spl3_5),
  inference(superposition,[unifier([subs(f30,[]),subs(f85,[])]),rewrite([equality(literal(f85,0)),from(c0_2(c3_2)),to(c1_2($true))]),rewritten_literal(literal(f30,0))],[f30,f85])).
tff(f89,plain,(
  c1_2($true) != c1_2($true) | (~spl3_3 | ~spl3_5)),
  inference(forward_demodulation,[unifier([subs(f88,[]),subs(f50,[])]),rewritten_literal(literal(f88,0))],[f88,f50])).
tff(f90,plain,(
  $false | (~spl3_3 | ~spl3_5)),
  inference(trivial_inequality_removal,[],[f89])).
tff(f91,plain,(
  ~spl3_3 | ~spl3_5),
  inference(avatar_contradiction_clause,[],[f90])).
tff(f94,plain,(
  c0_2(c3_2) = c1_2(bG0($true)) | ~spl3_2),
  inference(forward_demodulation,[unifier([subs(f71,[]),subs(f43,[])]),rewritten_literal(literal(f71,0))],[f71,f43])).
tff(f95,plain,(
  c0_2(c3_2) = c1_2($false) | ~spl3_2),
  inference(forward_demodulation,[unifier([subs(f94,[]),subs(f62,[])]),rewritten_literal(literal(f94,0))],[f94,f62])).
tff(f97,plain,(
  ($true != $true) | (bG2 = $false) | spl3_3),
  inference(superposition,[unifier([subs(f49,[]),subs(f32,[b(X0,bG2)])]),rewrite([equality(literal(f32,0)),from(bG2),to($true)]),rewritten_literal(literal(f49,0))],[f49,f32])).
tff(f98,plain,(
  (bG2 = $false) | spl3_3),
  inference(trivial_inequality_removal,[],[f97])).
tff(f105,plain,(
  c1_2(bG2) != c1_2($false) | ~spl3_2),
  inference(superposition,[unifier([subs(f30,[]),subs(f95,[])]),rewrite([equality(literal(f95,0)),from(c0_2(c3_2)),to(c1_2($false))]),rewritten_literal(literal(f30,0))],[f30,f95])).
tff(f106,plain,(
  c1_2($false) != c1_2($false) | (~spl3_2 | spl3_3)),
  inference(forward_demodulation,[unifier([subs(f105,[]),subs(f98,[])]),rewritten_literal(literal(f105,0))],[f105,f98])).
tff(f107,plain,(
  $false | (~spl3_2 | spl3_3)),
  inference(trivial_inequality_removal,[],[f106])).
tff(f108,plain,(
  ~spl3_2 | spl3_3),
  inference(avatar_contradiction_clause,[],[f107])).
cnf(s1, plain, ~spl3_1 | spl3_2, inference(sat_conversion,[],[f44])).
cnf(s3, plain, spl3_1 | ~spl3_2, inference(sat_conversion,[],[f46])).
cnf(s5, plain, spl3_1 | spl3_3, inference(sat_conversion,[],[f52])).
cnf(s6, plain, ~spl3_1 | ~spl3_3, inference(sat_conversion,[],[f53])).
cnf(s8, plain, spl3_2 | spl3_5, inference(sat_conversion,[],[f87])).
cnf(s9, plain, ~spl3_3 | ~spl3_5, inference(sat_conversion,[],[f91])).
cnf(s10, plain, ~spl3_2 | spl3_3, inference(sat_conversion,[],[f108])).
cnf(s11, plain, spl3_1, inference(rat,[],[s8,s9,s3,s5])).
cnf(s12, plain, ~spl3_3, inference(rat,[],[s6,s11])).
cnf(s13, plain, spl3_2, inference(rat,[],[s1,s11])).
cnf(s14, plain, $false, inference(rat,[],[s10,s12,s13])).
tff(f109,plain,(
  $false),
  inference(avatar_sat_refutation,[],[s14])).
% SZS output end Proof for tmp
"#

run_meta do
  let statement ← elabProp `(∀ {S : Type} (f : Prop → S) (g : S → S) (p : S → Prop) (a : S),
      (∀ x : Prop, g (f x) = f (¬ x)) → f (p a ∧ p a) = a → g a = f (¬ (p a ∧ p a)))
  let value ← forallTelescope statement fun xs goal => do
    withLocalDeclD `negatedGoal (mkNot goal) fun h => do
      let mut sources : Array Source := #[]
      for hyp in xs.extract 5 7 do
        sources := sources.push { name := ← hyp.fvarId!.getUserName, statement := ← inferType hyp,
                                  proof? := some hyp }
      sources := sources.push
        { name := `goal, role := .negatedConjecture, statement := mkNot goal, proof? := some h }
      let (problem, output, result) ← decodeFixture sources foolProof
      expect (output.dialect == .tf0) s!"expected FOOL in tf0, got {output.dialect}"
      let proof ← ok result
      proof.validate problem
      let rules := proof.steps.filterMap (·.inference?.map (·.rule))
      expect (rules.contains "fool_formula_definition" && rules.contains "fool_exhaustiveness_axiom")
        "the FOOL rules are missing"
      let falseProof ← Replay.replay problem output proof
      let closed := mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] falseProof)
      mkLambdaFVars xs closed
  let value ← instantiateMVars value
  expect (!value.hasSorry) "the FOOL replay contains sorry"
  addDecl (.thmDecl { name := `irReplayFool, levelParams := [], type := statement, value })

theorem ir_length_nil {α : Type u} : ([] : List α).length = 0 := rfl

/-- Vampire's TH1 proof for `ir_length_nil` used at `Nat`. Its THF printer
flattens a polymorphic constant applied only to types when it is an argument:
`c0_length @ X0 @ c1_nil @ X0` for `(c0_length @ X0) @ (c1_nil @ X0)`. -/
private def th1FlatProof : String := r#"
% SZS output start Proof for unknown
thf(type_def_5, type, t1_List: $tType > $tType).
thf(type_def_6, type, t0_Nat: $tType).
thf(func_def_0, type, c0_length: !>[X0: $tType]:(((t1_List @ X0) > t0_Nat))).
thf(func_def_1, type, c1_nil: !>[X0: $tType]:((t1_List @ X0))).
thf(func_def_2, type, c2_ofNat: t0_Nat).
thf(f1,axiom,(
  ! [X0 : $tType] : (((c0_length @ X0 @ c1_nil @ X0)) = c2_ofNat)),
  file('<stdin>','f0_ir_length_nil')).
thf(f2,negated_conjecture,(
  ~ (((c0_length @ t0_Nat @ c1_nil @ t0_Nat)) = c2_ofNat)),
  file('<stdin>','f1_goal')).
thf(f3,plain,(
  (c2_ofNat != ((c0_length @ t0_Nat @ c1_nil @ t0_Nat)))),
  inference(flattening,[],[f2])).
thf(f4,plain,(
  ( ! [X0 : $tType] : ((((c0_length @ X0 @ c1_nil @ X0)) = c2_ofNat)) )),
  inference(cnf_transformation,[binder_mapping([b(X0,X0)]),literal_permutation([0]),swapped_equalities([])],[f1])).
thf(f5,plain,(
  (c2_ofNat != ((c0_length @ t0_Nat @ c1_nil @ t0_Nat)))),
  inference(cnf_transformation,[binder_mapping([]),literal_permutation([0]),swapped_equalities([])],[f3])).
thf(f6,plain,(
  (c2_ofNat != c2_ofNat)),
  inference(constrained_superposition,[unifier([subs(f5,[]),subs(f4,[b(X0,$thf(t0_Nat))])]),constraints([]),rewrite([equality(literal(f4,0)),from($thf((c0_length @ t0_Nat @ c1_nil @ t0_Nat))),to($thf(c2_ofNat))]),rewritten_literal(literal(f5,0))],[f5,f4])).
thf(f7,plain,(
  $false),
  inference(trivial_inequality_removal,[],[f6])).
% SZS output end Proof for unknown
"#

/- TH1: a type-applied constant flattened into an argument spine decodes as
its parenthesized form, and the proof validates. -/
run_meta do
  let goal ← elabProp `(([] : List Nat).length = 0)
  let t ← translate #[{ name := ``ir_length_nil, statement := (← getConstInfo ``ir_length_nil).type },
    { name := `goal, role := .negatedConjecture, statement := mkNot goal }]
  expect t.rejected.isEmpty "a source was rejected"
  let output ← ok (t.problem.toTPTP .th1)
  let flat ← ok (← decodeProof t.problem output th1FlatProof)
  flat.validate t.problem
  let nested := th1FlatProof.replace "c0_length @ t0_Nat @ c1_nil @ t0_Nat"
    "(c0_length @ t0_Nat) @ (c1_nil @ t0_Nat)" |>.replace "c0_length @ X0 @ c1_nil @ X0"
    "(c0_length @ X0) @ (c1_nil @ X0)"
  let nested ← ok (← decodeProof t.problem output nested)
  for name in ["f1", "f2", "f4", "f5"] do
    let a := (flat.steps.find? (·.name == name)).get!
    let b := (nested.steps.find? (·.name == name)).get!
    expect (a.formula == b.formula) s!"{name} decodes differently when flattened"

/- Vampire also leaves type-applied constants unparenthesized on both
sides of equality. Exercise the exact printed shape and replay the
negated reflexive goal to a kernel-checked theorem. -/
private def replayFlatEquality (goal : Expr) (type : String) : MetaM Expr := do
  let t ← translate #[{ name := `goal, role := .negatedConjecture, statement := mkNot goal }]
  expect t.rejected.isEmpty "the equality goal was rejected"
  let output ← ok (t.problem.toTPTP .th1)
  let stdout := r#"
% SZS output start Proof for unknown
thf(f1,negated_conjecture,(
  ~ (c0_nil @ DATA_SORT = c0_nil @ DATA_SORT)),
  file('<stdin>','f0_goal')).
thf(f2,plain,(
  c0_nil @ DATA_SORT != c0_nil @ DATA_SORT),
  inference(flattening,[],[f1])).
thf(f3,plain,(
  $false),
  inference(trivial_inequality_removal,[],[f2])).
% SZS output end Proof for unknown
"#
  let stdout := stdout.replace "DATA_SORT" type
  let proof ← ok (← decodeProof t.problem output stdout)
  let groupedLeft := stdout.replace s!"c0_nil @ {type} != c0_nil @ {type}"
    s!"(c0_nil @ {type}) != c0_nil @ {type}"
  let grouped ← ok (← decodeProof t.problem output groupedLeft)
  expect (grouped.steps.map (·.formula) == proof.steps.map (·.formula))
    "grouping the equality's left operand changed the decoded proof"
  proof.validate t.problem
  withLocalDeclD `negatedGoal (mkNot goal) fun h => do
    let fact := { t.problem.facts[0]! with proof? := some h }
    let problem := { t.problem with facts := #[fact] }
    let falseProof ← Replay.replay problem output proof
    mkApp2 (mkConst ``Classical.byContradiction) goal <$> mkLambdaFVars #[h] falseProof

private structure BoxWithInhabited (α : Type) where
  value : α

private instance [Inhabited α] : Inhabited (BoxWithInhabited α) := ⟨⟨default⟩⟩

run_meta do
  let goal ← elabProp `(([] : List (BoxWithInhabited Nat)) = [])
  let value ← instantiateMVars (← replayFlatEquality goal "(t1_BoxWithInhabited @ t2_Nat)")
  expect (!value.hasSorry) "the equality replay contains sorry"
  addDecl (.thmDecl { name := `irReplayFlatEquality, levelParams := [], type := goal, value })

-- Classical choice can use the proof stored in a NonemptyType parameter.
-- It cannot produce a default for an empty type supplied as an argument.
run_meta do
  let goal ← elabProp `(([] : List (BoxWithInhabited Empty)) = [])
  let result ← observing (replayFlatEquality goal "(t1_BoxWithInhabited @ t2_Empty)")
  match result with
  | .error error =>
    expect (contains (← error.toMessageData.toString) "no `Nonempty` instance")
      "the empty type should be rejected during replay"
  | .ok _ => throwError "IR proof test failed: replay assumed Empty was nonempty"

/- Vampire prints unapplied negation without parentheses in THF application
spines, including inside typed certificate data. Prefix negation still
denotes an ordinary formula. -/
run_meta do
  let text := "
thf(f1, plain, (f @ ~ @ x)).
thf(f2, plain, (f @ x @ ~ @ y)).
thf(f3, plain, (~ @ x)).
thf(f4, plain, (f @ ~ ~ x)).
"
  let items ← ok (← parseVampireTSTPText "" text) >>= fun file => ok (Proof.items file)
  match items with
  | #[.formula "f1" _ (.app (.sym "f") [.connOp none, .sym "x"]) _,
      .formula "f2" _ (.app (.sym "f") [.sym "x", .connOp none, .sym "y"]) _,
      .formula "f3" _ (.app (.connOp none) [.sym "x"]) _,
      .formula "f4" _ (.app (.sym "f") [.not (.not (.sym "x"))]) _] => pure ()
  | _ => throwError "IR proof test failed: unexpected THF negation/application structure"

/- Vampire's FOOL certificates sometimes label a typed conditional term
as FOF formula data. Parse its compound condition without changing the
ordinary formula or FOF terms in the surrounding certificate. -/
run_meta do
  let text := "
tff(f1, plain, p,
  inference(example, [terms($fot(a), $fot($ite(p & ~q, a, b)), $fot(b))], [])).
"
  let items ← ok (← parseVampireTSTPText "" text) >>= fun file => ok (Proof.items file)
  match items with
  | #[.formula "f1" "plain" (.sym "p") _] => pure ()
  | _ => throwError "IR proof test failed: unexpected FOOL certificate structure"

-- Both resolution and superposition refer to X through their substitutions.
-- A grouped AVATAR tail must leave it in the leading universal prefix.
run_meta do
  let q := Raw.quant .all [("X", .sym "t")] (.app (.sym "p") [.var "X"])
  let tail := Raw.conn .or (.not (.sym "a")) (.sym "b")
  let avatar : Std.HashSet String := {"a", "b"}
  match Decode.normalizeAClause avatar (.chain .or [q, tail]) with
  | .quant .all [("X", _)] (.conn .or (.app (.sym "p") [.var "X"])
      (.conn .or (.not (.sym "a")) (.sym "b"))) => pure ()
  | _ => throwError "lost binder or split literals"
  match Decode.normalizeAClause avatar (.conn .or q (.chain .or [tail, .sym "c"])) with
  | .conn .or (.quant ..) _ => pure ()
  | _ => throwError "moved a quantifier across a regular disjunct"
