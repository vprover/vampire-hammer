import VampireHammer.Lemma
import VampireHammer.SourceNormalization
import VampireHammer.UnfoldingPlan.Sources
import VampireHammer.Export.SearchBudget

/-! Extend the unfolding plan after grounding.

A generic class operation can now refer to a concrete definition such as
`SimpleGraph.IsSubgraph`. Resolve the plan against these new occurrences
and keep the interface facts alongside their expanded forms. The per-fact
compatibility mode uses one round of the same selection and adds defining
equations at the selected occurrences. Separately, unary functions with a
definitional inverse can supply checked cancellation and injectivity laws. -/

register_option vampire.alignInstantiatedDefinitions : Bool := {
  defValue := true
  descr := "In per-fact unfolding mode, extend the ground problem with expanded copies and defining equations"
}

register_option vampire.definitionalInverses : Bool := {
  defValue := true
  descr := "Add `∀ x, g (f x) = x` for unary functions of the instantiated problem \
    that are inverse by definitional unfolding"
}

namespace VampireHammer.Export.DefinitionAlignment

open Lean Meta UnfoldingPlan

def labelPrefix : String := alignmentPrefix
def inverseLabelPrefix : String := "definitional inverse "

/-- Definitions selected per round, expanded copies per round, equations per
round, functions compared for inverses. -/
private def maxSelected : Nat := 8
private def maxCopies : Nat := 64
private def maxEquations : Nat := 32
private def maxFunctions : Nat := 32

-- Keep the existing inspection entry point for users of the exporter.
export VampireHammer.UnfoldingPlan (applicationRules)

/-- `binders`, restricted to those `e` or the retained binders' types use. -/
private def usedBinders (binders : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut kept := #[]
  let mut needed := collectFVars {} e
  for binder in binders.reverse do
    if needed.fvarSet.contains binder.fvarId! then
      kept := kept.push binder
      needed := collectFVars needed (← inferType binder)
  return kept.reverse

/-- Close a defining equation over just the binders it uses. -/
private def equation? (original : LocalContext) (factSide : Side) (name : Name) (e body : Expr) :
    MetaM (Option Lemma) := do
  let binders := (← getLCtx).getFVars.filter fun x => !original.contains x.fvarId!
  let prop ← isProp e
  let statement ← if prop then pure (mkIff e body) else mkEq e body
  let kept ← usedBinders binders statement
  let refl ← if prop then pure (mkApp (mkConst ``Iff.refl) e) else mkEqRefl e
  let proof ← mkLambdaFVars kept (← mkExpectedTypeHint refl statement)
  let type ← SourceNormalization.normalizeSyntax (← mkForallFVars kept statement)
  if ← isTautology type then return none
  return some ⟨⟨proof, type, .leaf s!"{labelPrefix}{factSide.tag} equation of {name}"⟩, #[]⟩

/-- In per-fact mode keep the single round of ground equations, using the
same keys, selection criteria, and checked expansions as the other modes. -/
def alignDefinitions (facts : Array Lemma) (p : Plan := {}) : MetaM (Array Lemma) := do
  let facts := facts.filter (·.params.isEmpty)
  let p ← p.resolveLemmas facts (rounds := 1)
  let p := { p with selected := p.selected.extract 0 maxSelected }
  if p.selected.isEmpty then return #[]
  let original ← getLCtx
  let equations ← IO.mkRef (#[] : Array Lemma)
  for fact in facts do
    if (← equations.get).size >= maxEquations then break
    let factSide := side fact.deriv
    let _ ← Meta.transform fact.type (pre := fun e => do
      if (← equations.get).size >= maxEquations then return .done e
      unless e.isApp || e.isConst do return .continue e
      let some (name, body) ← p.selectedStep? e | return .continue e
      if let some (some equation) ← observing? (equation? original factSide name e body) then
        unless (← equations.get).any (·.type == equation.type) do equations.modify (·.push equation)
      return .continue e)
  return (← equations.get) ++ (← p.instantiatedCopies facts).extract 0 maxCopies

/-- Closed unary functions `f : α → β` applied in the facts. -/
private def unaryFunctions (facts : Array Lemma) : MetaM (Array Expr) := do
  let original ← getLCtx
  let found ← IO.mkRef (#[] : Array Expr)
  for fact in facts do
    let _ ← Meta.transform fact.type (pre := fun e => do
      if (← found.get).size >= maxFunctions then return .done e
      let .app function _ := e | return .continue e
      if function.hasAnyFVar (fun id => !original.contains id) || (← found.get).contains function then
        return .continue e
      let type ← try whnfR (← inferType function) catch _ => return .continue e
      if let .forallE _ domain codomain _ := type then
        if !codomain.hasLooseBVars && !(← isProp domain) && !(← isProp e) then
          found.modify (·.push function)
      return .continue e)
  found.get

/-- `∀ x y, f x = f y → x = y` when `f` is, up to unfolding, the projection of
a structure with a single field: `x` is `⟨f x⟩` by structure eta, so the
constructor is a left inverse even when it does not occur in the problem
(`Quiver.Hom.unmop`, `Opposite.unop`, `Multiplicative.toAdd`). -/
private def projectionInjectivity? (f : Expr) : MetaM (Option Lemma) := do
  let saved ← saveState
  -- `try` does not catch the heartbeat limit.
  tryCatchRuntimeEx (withMaxHeartbeats 2000 <| withNewMCtxDepth do
      let .forallE _ domain _ _ ← whnfR (← inferType f) | return none
      let structureType ← whnf domain
      let .const structureName levels := structureType.getAppFn | return none
      let env ← getEnv
      let some info := getStructureInfo? env structureName | return none
      unless info.fieldNames.size == 1 && !(← isClass? structureType).isSome do return none
      let some (.inductInfo inductiveInfo) := env.find? structureName | return none
      let [constructor] := inductiveInfo.ctors | return none
      let parameters := structureType.getAppArgs.extract 0 inductiveInfo.numParams
      let mk := mkAppN (mkConst constructor levels) parameters
      withLocalDeclD `x domain fun x => withLocalDeclD `y domain fun y => do
        unless ← withTransparency .default <|
            isDefEq (mkApp f x) (.proj structureName 0 x) do return none
        let premise ← mkEq (mkApp f x) (mkApp f y)
        withLocalDeclD `h premise fun h => do
          let statement ← mkEq x y
          let lifted ← mkCongrArg mk h
          let proof ← mkLambdaFVars #[x, y, h] (← mkExpectedTypeHint lifted statement)
          let type ← mkForallFVars #[x, y] (← mkArrow premise statement)
          return some ⟨⟨proof, type, .leaf s!"{inverseLabelPrefix}injective {f}"⟩, #[]⟩)
    fun error => do
      if error.isInterrupt then throw error
      saved.restore
      return none

/-- `∀ x, g (f x) = x` for functions of the facts that are inverse by unfolding. -/
def definitionalInverses (facts : Array Lemma) : MetaM (Array Lemma) := do
  let functions ← unaryFunctions facts
  let mut added := #[]
  for f in functions do
    let .forallE _ domain codomain _ ← whnfR (← inferType f) | continue
    for g in functions do
      let .forallE _ domain' codomain' _ ← whnfR (← inferType g) | continue
      let saved ← saveState
      let inverse ← tryCatchRuntimeEx
        (withMaxHeartbeats 2000 <| withNewMCtxDepth <| withTransparency .default do
          -- The types must agree without unfolding: `Set.ofPred ∘ Set.ofPred`
          -- typechecks only because `Set α` unfolds to `α → Prop`.
          unless ← withTransparency .instances (isDefEq codomain domain' <&&> isDefEq codomain' domain) do
            return none
          withLocalDeclD `x domain fun x => do
            let composite := mkApp g (mkApp f x)
            unless ← isDefEq composite x do return none
            let statement ← mkEq composite x
            return some (← mkForallFVars #[x] statement,
              ← mkLambdaFVars #[x] (← mkExpectedTypeHint (← mkEqRefl x) statement)))
        fun error => do if error.isInterrupt then throw error else pure none
      saved.restore
      if let some (type, proof) := inverse then
        trace[vampire.unfold] "Definitional inverse: {type}"
        added := added.push ⟨⟨proof, type, .leaf s!"{inverseLabelPrefix}{g} ∘ {f}"⟩, #[]⟩
    if let some injective ← projectionInjectivity? f then
      trace[vampire.unfold] "Definitional injectivity: {injective.type}"
      added := added.push injective
  return added

/-- New ground applications can expose definitions absent from the source
statements. Extend the source plan for this ground variant alone. -/
private def expandInstantiated (p : Plan) (facts : Array Lemma) : MetaM (Array Lemma) := do
  let ground := facts.filter (·.params.isEmpty)
  (← p.resolveLemmas ground).instantiatedCopies ground

/-- Supply the additional checked facts for one ground problem. -/
def extend (facts : Array Lemma)
    (discoverInverses : MetaM (Array Lemma) → MetaM (Array Lemma) := id)
    (p : Plan := {}) : MetaM (Array Lemma) := do
  let options ← getOptions
  -- The wide route can also expose projections through concrete definitions
  -- (e.g. a matrix constructor hidden behind a coercion). Keep the original
  -- facts and use the same checked expansions as the planning mode.
  let aligned ← if SourceNormalization.unfoldMode options == .grind then do
      if facts.size > 32 || !vampire.unfoldingPlan.get options then pure #[] else
        let budget ← SearchBudget.create 12000
        let some expanded ← budget.run (expandInstantiated p facts)
          | pure #[]
        -- Keep unary applications (including sets represented as predicates).
        -- A plan over arbitrary binary operations and relations, as in a
        -- covariance axiom, can make replay much larger even for two facts.
        if expanded.size > 3 || expanded.any (fun copy =>
            (copy.type.find? fun e => e.isApp && e.appFn!.isApp && e.getAppFn.isBVar).isSome) then
          pure #[]
        else pure expanded
    else if vampire.unfoldingPlan.get options then
      expandInstantiated p facts
    else if vampire.alignInstantiatedDefinitions.get options then alignDefinitions facts p
    else pure #[]
  let inverses ← if vampire.definitionalInverses.get options then
    discoverInverses (definitionalInverses facts) else pure #[]
  return aligned ++ inverses

end VampireHammer.Export.DefinitionAlignment
