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

private structure Unary where
  fn : Expr
  domain : Expr
  codomain : Expr

/-- The function itself must be closed over any surrounding quantifiers.
Its argument may be a bound variable. -/
private def unary? (fn : Expr) : MetaM (Option Unary) := do
  let .forallE _ domain codomain _ ← whnfR (← inferType fn) | return none
  if codomain.hasLooseBVars || (← isProp domain) then return none
  if let .sort level ← whnfD codomain then
    if (← instantiateLevelMVars level).isAlwaysZero then return none
  return some { fn, domain, codomain }

/-- Check each signature once. Give the functions in written compositions
first claim on the finite candidate list, even after many unrelated facts.
Syntactic type equality here is only a priority hint. The general pass
below still checks definitionally equal types. -/
private def unaryFunctions (facts : Array Lemma) :
    MetaM (Array Unary × Std.HashSet (Expr × Expr)) := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Option Unary))
  let lookup (fn : Expr) : MetaM (Option Unary) := do
    if fn.hasLooseBVars then return none
    if let some hit := (← cache.get)[fn]? then return hit
    let result ← try unary? fn catch _ => pure none
    cache.modify (·.insert fn result)
    return result
  let ordinary ← IO.mkRef (#[] : Array Unary)
  let priority ← IO.mkRef (#[] : Array Unary)
  let observed ← IO.mkRef ({} : Std.HashSet (Expr × Expr))
  let remember (ref : IO.Ref (Array Unary)) (f : Unary) : MetaM Unit := do
    if (← ref.get).size < maxFunctions && !(← ref.get).any (·.fn == f.fn) then
      ref.modify (·.push f)
  for fact in facts do
    if (← priority.get).size >= maxFunctions then break
    -- Visit applications with their full argument lists. Visiting the
    -- curried prefixes as well would fill the slots with partial uses of
    -- ordinary binary operators and logical constants.
    let _ ← Core.transform fact.type (pre := fun e => do
      let .app fn arg := e | return .continue
      let arg := arg.consumeMData
      if !arg.isApp && (← ordinary.get).size >= maxFunctions then return .continue
      let some g ← lookup fn | return .continue
      remember ordinary g
      let .app inner _ := arg | return .continue
      let some f ← lookup inner | return .continue
      unless f.domain == g.codomain do return .continue
      observed.modify (·.insert (f.fn, g.fn))
      remember priority f
      remember priority g
      return .continue)
  for f in ← ordinary.get do remember priority f
  return (← priority.get, ← observed.get)

/-- `∀ x y, f x = f y → x = y` when `f` is, up to unfolding, the projection of
a structure with a single field: `x` is `⟨f x⟩` by structure eta, so the
constructor is a left inverse even when it does not occur in the problem
(`Quiver.Hom.unmop`, `Opposite.unop`, `Multiplicative.toAdd`). -/
private def projectionInjectivity? (f domain : Expr) : MetaM (Option Lemma) := do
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
      return some ⟨⟨proof, type, .leaf s!"{inverseLabelPrefix}injective {f}"⟩, #[]⟩

private def inverse? (f g : Unary) : MetaM (Option Lemma) := withTransparency .default do
  -- The types must agree without unfolding: `Set.ofPred ∘ Set.ofPred`
  -- typechecks only because `Set α` unfolds to `α → Prop`.
  unless ← withTransparency .instances
      (isDefEq f.codomain g.domain <&&> isDefEq g.codomain f.domain) do return none
  withLocalDeclD `x f.domain fun x => do
    let composite := mkApp g.fn (mkApp f.fn x)
    unless ← isDefEq composite x do return none
    let statement ← mkEq composite x
    let type ← mkForallFVars #[x] statement
    let proof ← mkLambdaFVars #[x] (← mkExpectedTypeHint (← mkEqRefl x) statement)
    return some ⟨⟨proof, type, .leaf s!"{inverseLabelPrefix}{g.fn} ∘ {f.fn}"⟩, #[]⟩

/-- First try compositions written in the facts, then projections and
finally functions observed separately. All attempts draw from one deadline.
Keep earlier checked laws if the optional fallback runs out of time. -/
def definitionalInverses (facts : Array Lemma) : MetaM (Array Lemma) := do
  let budget ← SearchBudget.create 2000
  let some (functions, observed) ← budget.run (unaryFunctions facts) | return #[]
  let pairs (direct : Bool) (laws : Array Lemma) : MetaM (Array Lemma) := do
    let mut laws := laws
    for f in functions do
      for g in functions do
        if observed.contains (f.fn, g.fn) != direct then continue
        if ← budget.exhausted then return laws
        if let some (some law) ← budget.run (withNewMCtxDepth (inverse? f g)) then
          trace[vampire.unfold] "Definitional inverse: {law.type}"
          laws := laws.push law
    return laws
  let mut laws ← if observed.isEmpty then pure #[] else pairs true #[]
  for f in functions do
    if ← budget.exhausted then return laws
    if let some (some law) ← budget.run (withNewMCtxDepth (projectionInjectivity? f.fn f.domain)) then
      trace[vampire.unfold] "Definitional injectivity: {law.type}"
      laws := laws.push law
  pairs false laws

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
