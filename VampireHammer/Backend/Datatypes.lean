import VampireHammer.Backend.Preprocessing
import VampireHammer.Backend.Instantiation
import VampireHammer.Backend.Sat
import VampireHammer.StrictTactic

/-!
Vampire's datatype reasoning (`--induction struct`).

* A structural induction formula `(φ(c₁) ∧ …) → ∀ x, φ(x)` is a parentless
  theory axiom. It is proved by applying a datatype's induction law (its
  recursor at a `Prop` motive, `RuleInput.datatypeLaws`): unifying the law's
  conclusion `∀ t, motive t` with the formula's determines the datatype, its
  type arguments and `motive := fun x => φ(x)`. Each minor premise is one
  conjunct of the formula's antecedent, up to the order of the bound
  variables, the grouping of the induction hypotheses and the orientation of
  equations: the conjunct's conclusion is unified with the minor's modulo
  equation orientation (`VampLean.symmUnify`), which also instantiates its
  variables, and its hypotheses are the minor's induction hypotheses.
* Vampire clausifies induction formulas with NewCNF, which Skolemizes inside
  the `cnf_transformation` (`skolemize(X0, $fot(sK2))`). The Skolem constants
  are bound by replay as for `skolemize` steps: the witnesses of the prenexed
  parent. The handler checks that they are those witnesses, restates the
  parent's Skolemized instance over them and leaves the clause to the ordinary
  CNF handler.

* An induction hyperresolution carries one substitution per parent
  (`unifier([subs(…)])`); the conclusion is a propositional consequence of the
  instantiated parents (`propositionalConsequence`).
* A term algebra inference names the premise literal it acts on
  (`term_algebra_literal(literal(fP,i))`). It is the propositional consequence
  of the premise and one theory lemma about that literal, proved from the
  datatype laws or by congruence: `¬ c x̄ = d ȳ` (distinctness),
  `¬ c s̄ = c t̄ ∨ sⱼ = tⱼ` (positive injectivity) and
  `c s̄ = c t̄ ∨ s₁ ≠ t₁ ∨ …` (negative injectivity). The distinctness and
  injectivity axioms are such lemmas themselves.
-/

namespace VampireHammer.Backend

open Lean Meta Elab Tactic
open Internal
open VampireHammer.ClauseMeta

/-- Introduce the leading non-propositional binders of `goal`. -/
private partial def introTypeBinders (goal : MVarId) : MetaM MVarId := do
  let type ← whnfR (← goal.getType)
  let .forallE _ domain _ _ := type | return goal
  if ← isProp domain then return goal
  let (_, goal) ← goal.intro1
  introTypeBinders goal

/-- The proof and the proofs of the nested conjuncts of a conjunction. -/
private partial def conjuncts (proof : Expr) : MetaM (Array Expr) := do
  let type ← instantiateMVars (← inferType proof)
  let some _ := type.and? | return #[proof]
  return #[proof] ++ (← conjuncts (← mkAppM ``And.left #[proof])) ++
    (← conjuncts (← mkAppM ``And.right #[proof]))

/-- `proof` restated at `expected`, which agrees with its type up to the
orientation of equations; this may instantiate metavariables of `expected`. -/
private def transport? (proof expected : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let equation ← VampLean.symmUnify (← inferType proof) expected
    return some (← mkEqMP equation proof)
  catch _ =>
    saved.restore
    return none

/-- A proof of `goal` from the hypotheses, splitting conjunctions. -/
private partial def fromHypotheses (goal : Expr) (hypotheses : Array Expr) : MetaM (Option Expr) := do
  let goal ← instantiateMVars goal
  for h in hypotheses do
    if let some proof ← transport? h goal then return some proof
  let some (a, b) := goal.and? | return none
  let some left ← fromHypotheses a hypotheses | return none
  let some right ← fromHypotheses b hypotheses | return none
  return some (← mkAppM ``And.intro #[left, right])

/-- Close a minor premise `∀ x̄, ih₁ → … → φ(c x̄)` of an induction law with a
case `∀ ȳ, (h₁ ∧ …) → φ'(c ȳ)` of the induction formula's antecedent. -/
private def closeMinor (minor : MVarId) (cases : Array Expr) : MetaM Bool := do
  let (opened, minor) ← minor.intros
  minor.withContext do
    let goal ← instantiateMVars (← minor.getType)
    let hypotheses ← opened.filterMapM fun h => do
      let h := mkFVar h
      return if ← isProp (← inferType h) then some h else none
    for case in cases do
      let saved ← saveState
      let (xs, _, conclusion) ← forallMetaTelescope (← inferType case)
      let some equation ← (try some <$> VampLean.symmUnify conclusion goal catch _ => pure none)
        | saved.restore; continue
      let mut complete := true
      for x in xs do
        if ← x.mvarId!.isAssigned then continue
        let type ← instantiateMVars (← inferType x)
        unless ← isProp type do complete := false; break
        let some proof ← fromHypotheses type hypotheses | complete := false; break
        x.mvarId!.assign proof
      let proof ← instantiateMVars (← mkEqMP equation (mkAppN case xs))
      if complete && !proof.hasExprMVar then
        minor.assign proof
        return true
      saved.restore
    return false

/-- Prove a structural induction formula from an induction law. -/
def structuralInductionFormula (input : RuleInput) : MetaM (Option Expr) := do
  unless input.sourceProof?.isNone && input.parents.isEmpty do return none
  for law in input.datatypeLaws do
    let saved ← saveState
    try
      let goal ← mkGoalWithout input.target input.sourceFVars
      let goalExpr := Expr.mvar goal
      let goal ← introTypeBinders goal
      let (_, goal) ← goal.intro `vampireInductionPremise
      let minors ← goal.apply law
      let cases ← goal.withContext do
        let some premise := (← getLCtx).findFromUserName? `vampireInductionPremise
          | throwError "lost the induction premise"
        conjuncts premise.toExpr
      for minor in minors do
        if ← minor.isAssigned then continue
        minor.headBetaType
        if ← closeMinor minor cases then continue
        trace[vampire.replay] "structural induction {input.step.name}: minor{indentExpr (← minor.getType)}\nhas no matching case; using `grind`"
        let (remaining, _) ← VampireHammer.runTacticStrict minor (← `(tactic| grind))
        unless remaining.isEmpty do throwError "open minor premise"
      let proof ← instantiateMVars goalExpr
      if proof.hasExprMVar then throwError "incomplete induction proof"
      trace[vampire.replay] "structural induction {input.step.name}: from {← inferType law}"
      return some proof
    catch error =>
      trace[vampire.replay] "structural induction {input.step.name}: law {← inferType law} failed: {error.toMessageData}"
      saved.restore
  return none

/-- The CNF certificate entries of a NewCNF step, which describe the clause in
terms of the Skolemized formula rather than the parent. -/
private def newCnfEntries : List String :=
  ["newcnf", "binder_mapping", "literal_permutation", "swapped_equalities", "skolemize",
   "new_symbols", "status"]

/-- A NewCNF `cnf_transformation` that Skolemizes its parent. -/
def newCnfSkolemized (input : RuleInput) (inference : Inference) (info : NewCnfSkolemization) :
    MetaM (Option Expr) := do
  unless input.sourceProof?.isNone && input.parents.size == 1 do return none
  let some parent := input.parents[0]? | return none
  if parent.clauseForm then return none
  let residual? ← if info.bindings.isEmpty then pure (some (parent.proof, ← inferType parent.proof))
    else withConfig (fun config => { config with zetaDelta := true }) do
    let some prenexed ← BackendSkolemization.existsPrenex parent.proof parent.existentialVariables
      | return none
    let mut residual := prenexed.proof
    let mut witnesses := #[]
    for variableName in prenexed.variables do
      let some binding := info.bindings.find? (·.existentialVariable == variableName) | return none
      let some symbol := input.symbols.get? binding.symbol | return none
      let some (witness, next) ← BackendSkolemization.chooseWitness residual | return none
      unless ← isDefEq witness symbol do return none
      witnesses := witnesses.push (witness, symbol)
      residual := next
    -- State the instance over the Skolem symbols, which stay folded below.
    let mut type ← instantiateMVars (← inferType residual)
    for (witness, symbol) in witnesses.reverse do
      type := (← kabstract type witness).instantiate1 symbol
    unless ← isDefEq type (← inferType residual) do return none
    return some (mkExpectedPropHint residual type, type)
  let some (residual, type) := residual? | return none
  let cleaned := inference.info.filter fun
    | .application name _ => !newCnfEntries.contains name
    | _ => true
  let step := { input.step with inference? := some { inference with info := cleaned } }
  let parent := { parent with
    proof := residual, target := type, existentialVariables := #[]
    cnfCandidates := BackendPreprocessing.prepareCnf residual }
  preprocessWithVampLean { input with step, parents := #[parent] } "cnf_transformation"

/-! ## Clause inferences -/

/-- A ground clause proved by refuting the complements of its literals
(`negatedClauseFacts`) with `refute`. -/
private def lemmaClause (literals : Array Expr) (refute : Array Expr → MetaM (Option Expr)) :
    MetaM (Option GroundClause) := do
  let type ← holdsType literals
  withLocalDeclD `vampireLemmaNegation (mkNot type) fun negative => do
    let facts ← negatedClauseFacts literals negative
    let some conflict ← refute facts | return none
    unless ← isDefEq (← inferType conflict) (mkConst ``False) do return none
    let body ← mkLambdaFVars #[negative] conflict
    return some ⟨literals, ← mkAppOptM ``Classical.byContradiction #[some type, some body]⟩

/-- `proof : a = b` stated as `expected`: itself or its symmetric. -/
private def oriented? (proof expected : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  if ← isDefEq (← inferType proof) expected then return some proof
  saved.restore
  let some (_, _, _) := (← instantiateMVars (← inferType proof)).eq? | return none
  let symmetric ← mkEqSymm proof
  if ← isDefEq (← inferType symmetric) expected then return some symmetric
  saved.restore
  return none

/-- Apply a datatype law to `premise`: its binders become metavariables up to
the hypothesis `premise` proves, its last proposition binder (injectivity,
`c x̄ = c ȳ → …`), or the negated equation of a law `¬ c x̄ = d ȳ`
(distinctness). Either orientation of the premise equation is accepted. -/
private def applyLaw? (law premise : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  let (xs, _, body) ← forallMetaTelescope (← inferType law)
  let applied := mkAppN law xs
  let (hypothesis, finish) ← if let some negated := body.not? then
      pure (negated, fun (proof : Expr) => mkApp applied proof)
    else
      let some last := xs.back? | saved.restore; return none
      pure (← inferType last, fun (proof : Expr) =>
        (mkAppN law (xs.pop.push proof)))
  unless ← isProp hypothesis do saved.restore; return none
  for candidate in #[premise, ← (try mkEqSymm premise catch _ => pure premise)] do
    let attempt ← saveState
    if ← isDefEq (← inferType candidate) hypothesis then
      let result ← instantiateMVars (finish candidate)
      unless result.hasExprMVar do return some result
    attempt.restore
  saved.restore
  return none

/-- Refute facts with the datatype laws: a distinctness law refutes an
equation of distinct constructors; an injectivity law turns an equation of
equal constructors into equations of their arguments, one of which another
fact denies. -/
private def refuteWithLaws (laws facts : Array Expr) : MetaM (Option Expr) := do
  for fact in facts do
    for law in laws do
      let some result ← applyLaw? law fact | continue
      if (← whnfR (← inferType result)).isConstOf ``False then return some result
      for part in ← conjuncts result do
        for other in facts do
          let some denied ← notArgument? (← inferType other) | continue
          if let some proof ← oriented? part denied then return some (mkApp other proof)
  return none

/-- Refute a fact `¬ f a₁ … aₙ = f b₁ … bₙ` by congruence from facts `aᵢ = bᵢ`. -/
private def refuteByCongruence (facts : Array Expr) : MetaM (Option Expr) := do
  for fact in facts do
    let some equation ← notArgument? (← inferType fact) | continue
    let some (_, lhs, rhs) := (← instantiateMVars equation).eq? | continue
    let (f, as) := (lhs.getAppFn, lhs.getAppArgs)
    let (g, bs) := (rhs.getAppFn, rhs.getAppArgs)
    unless as.size == bs.size && (← isDefEq f g) do continue
    -- The type arguments, and any equal leading arguments, are the function.
    let mut prefixLength := 0
    while h : prefixLength < as.size do
      unless ← isDefEq as[prefixLength] bs[prefixLength]! do break
      prefixLength := prefixLength + 1
    let mut proof ← mkEqRefl (mkAppN f (as.extract 0 prefixLength))
    let mut complete := true
    for i in [prefixLength:as.size] do
      let argument ← if ← isDefEq as[i]! bs[i]! then mkEqRefl as[i]! else do
        let expected ← mkEq as[i]! bs[i]!
        let mut found := none
        for other in facts do
          if let some p ← oriented? other expected then found := some p; break
        let some p := found | complete := false; break
        pure p
      proof ← mkCongr proof argument
    if complete then return some (mkApp fact proof)
  return none

/-- Orient the equations of ground clauses alike, as Vampire's propositional
reasoning sees equality up to symmetry: an equation whose symmetric spelling
occurs in the target or an earlier clause is flipped to it. -/
private def orientClauses (clauses : Array GroundClause) (target : Array Expr) :
    MetaM (Option (Array GroundClause)) := do
  let atomOf (literal : Expr) : MetaM Expr := return (← notArgument? literal).getD literal
  let mut seen ← target.mapM atomOf
  let mut result := #[]
  for clause in clauses do
    let mut current := clause
    for i in [:clause.literals.size] do
      let literal ← instantiateMVars current.literals[i]!
      let negated ← notArgument? literal
      let atom := negated.getD literal
      if seen.contains atom then continue
      let some (type, l, r) := atom.eq? | seen := seen.push atom; continue
      let flipped := mkApp3 atom.appFn!.appFn!.appFn! type r l
      if seen.contains flipped then
        let targetLiteral := if negated.isSome then mkNot flipped else flipped
        let some (proof, oriented) ← orientLiteralAt current.proof current.literals.toList i targetLiteral
          | return none
        current := ⟨oriented.toArray, proof⟩
      else
        seen := seen.push atom
    result := result.push current
  return some result

/-- The equation `a = b` as the clause `target` spells it (possibly `b = a`). -/
private def spelledAs (target : Array Expr) (a b : Expr) : MetaM Expr := do
  for literal in target do
    let atom := (← notArgument? literal).getD literal
    let some (_, l, r) := atom.eq? | continue
    if (← isDefEq l b) && (← isDefEq r a) then return atom
  mkEq a b

/-- The number of leading type arguments of a constructor application. -/
private def typeArgumentCount (args : Array Expr) : MetaM Nat := do
  let mut count := 0
  for arg in args do
    let type ← whnfR (← inferType arg)
    unless type.isConstOf ``NonemptyType || type.isSort do break
    count := count + 1
  return count

/-- The term algebra inferences, and the distinctness and injectivity axioms. -/
def termAlgebraInference (input : RuleInput) (inference : Inference) : MetaM (Option Expr) := do
  unless input.sourceProof?.isNone do return none
  let laws := input.datatypeLaws
  -- An axiom printed before the clause phase is a formula: its disjuncts.
  if input.parents.isEmpty && !storesClauseForm input then
    return ← underConclusionBinders input fun _ body => do
      let literals ← flattenClause body
      let some lemma ← lemmaClause literals (refuteWithLaws laws) | return none
      fromClauseForm lemma.proof body 0 (some literals)
  unless storesClauseForm input do return none
  underConclusionBinders input fun bindings _ => do
    let some target := targetClauseLiterals? input bindings | return none
    if input.parents.isEmpty then
      let some lemma ← lemmaClause target (refuteWithLaws laws) | return none
      return some lemma.proof
    let some info := inference.termAlgebraLiteral? | return none
    let #[parent] := input.parents | return none
    unless parent.clauseForm && info.literal.parent == parent.parent.name do return none
    let substitutions := #[({ parent := parent.parent.name, bindings := #[] } : ParentSubstitution)]
    let some instantiated ← instantiateParents input substitutions bindings | return none
    let some clauses := (← instantiated.mapM fun (proof, type) => groundClause proof type).mapM id
      | return none
    let some premise := clauses[0]? | return none
    let some literal := premise.literals[info.literal.index]? | return none
    let literal ← instantiateMVars literal
    let lemma? ← match inference.rule with
      | "term_algebras_distinctness" => lemmaClause #[mkNot literal] (refuteWithLaws laws)
      | "term_algebras_positive_injectivity_(simplifying)" | "term_algebras_injectivity_(generating)" => do
        let some (_, lhs, rhs) := literal.eq? | return none
        let (as, bs) := (lhs.getAppArgs, rhs.getAppArgs)
        let i := (← typeArgumentCount as) + info.argument
        let (some a, some b) := (as[i]?, bs[i]?) | return none
        lemmaClause #[mkNot literal, ← spelledAs target a b] (refuteWithLaws laws)
      | "term_algebras_negative_injectivity_(simplifying)" => do
        let some equation ← notArgument? literal | return none
        let some (_, lhs, rhs) := equation.eq? | return none
        let (as, bs) := (lhs.getAppArgs, rhs.getAppArgs)
        unless as.size == bs.size && (← isDefEq lhs.getAppFn rhs.getAppFn) do return none
        let start ← typeArgumentCount as
        unless start < as.size do return none
        let mut disequations := #[]
        for i in [start:as.size] do
          disequations := disequations.push (mkNot (← spelledAs target as[i]! bs[i]!))
        lemmaClause (#[equation] ++ disequations) refuteByCongruence
      | _ => pure none
    let some lemma := lemma? | return none
    let some clauses ← orientClauses (clauses.push lemma) target | return none
    propositionalConsequence input clauses target

/-- An induction hyperresolution: the instantiated parents propositionally
entail the conclusion. -/
def inductionHyperresolution (input : RuleInput) (substitutions : Array ParentSubstitution) :
    MetaM (Option Expr) := do
  unless input.sourceProof?.isNone && !input.parents.isEmpty && input.parents.all (·.clauseForm) &&
      substitutions.size == input.parents.size &&
      (input.parents.zip substitutions).all (fun (parent, s) => parent.parent.name == s.parent) do
    return none
  underConclusionBinders input fun bindings _ => do
    let some target := targetClauseLiterals? input bindings | return none
    let some instantiated ← instantiateParents input substitutions bindings
      | trace[vampire.replay] "induction hyperresolution {input.step.name}: the substitutions do not apply"
        return none
    let some clauses := (← instantiated.mapM fun (proof, type) => groundClause proof type).mapM id
      | return none
    let some clauses ← orientClauses clauses target | return none
    let result ← propositionalConsequence input clauses target
    if result.isNone then
      trace[vampire.replay] "induction hyperresolution {input.step.name}: {clauses.map (·.literals)} do not entail {target}"
    return result

end VampireHammer.Backend
