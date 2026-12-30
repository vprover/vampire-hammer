import VampireHammer.IR.Instances
import VampireHammer.IR.FailureReport
import VampireHammer.Export.Premises
import VampireHammer.Export.DefinitionAlignment
import VampireHammer.Export.CoercionNormalization

/-! Select and order the checked facts added to each export variant.
The frontend translates these sources against the variant's existing signature. -/

namespace VampireHammer.IR

open Lean Meta

/-- An enriched fact as a translation source. -/
def Source.ofLemma (lemma : Lemma) : Source :=
  let label := lemma.deriv.toString
  let name := if label.startsWith "❰" then (label.drop 1).dropEnd 1
    else if label.startsWith "lctxLem " then label.drop 8 else label
  { name := Name.mkSimple name.toString, statement := lemma.type, proof? := some lemma.proof
    role := if label == Export.Internal.negatedGoalLabel then .negatedConjecture else .axiom }

/-- The base retry defers instance specialization and general ground enrichment.
It keeps the same selected source implications as the focused export. -/
inductive ExportProfile where
  | wide | focused | base
  deriving BEq

/-- Different paths through a class hierarchy can denote the same order.
Use one representative even on the reduced export. For polymorphic facts,
the paths can agree only after instantiation, so include checked equations
between the instance terms. Both steps share a budget on the base route. -/
def ExportProfile.normalizeInstances (profile : ExportProfile) (sources : Array Source)
    (fixedLevels : List Name) (selected : Name → Bool := fun _ => false) : MetaM (Array Source) := do
  let options ← getOptions
  unless vampire.irInstances.get options do return sources
  let mode := vampire.irInstanceMode.get options
  let monomorphize := mode == "monomorphize"
  if profile == .focused && mode == "specialize" then
    return ← Instances.canonicalize (← Instances.focusedInstances sources fixedLevels selected)
  if profile == .base then
    let budget ← Export.SearchBudget.create 1000
    let some sources ← budget.run (Instances.canonicalize sources) | return sources
    if monomorphize then return sources
    let equations ← budget.run (Instances.instanceEquations sources fixedLevels (limit := 2))
    return sources ++ (equations.getD #[]).extract 0 8
  let sources ← Instances.canonicalize sources
  if monomorphize then return sources
  if mode == "specialize" then
    let budget ← Export.SearchBudget.create 8000
    let extra ← budget.run (Instances.specializedEquations sources fixedLevels selected)
    return sources ++ extra.getD #[]
  return sources ++ (← Instances.instanceEquations sources fixedLevels)

/-- Shared decisions for the primary and ground exports. Discovery itself
runs on each variant, since they can have different facts and signatures. -/
structure AlignmentContext where
  profile : ExportProfile
  plan : UnfoldingPlan.Plan
  labels : Std.HashMap Name DTr
  fixedLevels : List Name
  report? : Option FailureReport.Recorder
  route : String

/-- Try a selected implication on its own when it already uses the goal
relation. The wide retry still gets the full alignment pass. -/
def AlignmentContext.enabled (ctx : AlignmentContext) (options : Options)
    (problem : Problem) : Bool :=
  let grind := SourceNormalization.unfoldMode options == .grind
  let plan := ctx.plan
  vampire.irAlignDefinitions.get options && match ctx.profile with
    | .base => grind && !plan.requested.isEmpty
    | .focused => grind && plan.comparison?.isNone &&
        (plan.shared.isEmpty || !plan.explicit.isEmpty ||
          !plan.shared.all fun d => problem.facts.any fun f => ctx.labels[f.name]? == some d)
    | .wide => true

/-- Recover premise labels for the definition and coercion passes. Only
proof-bearing ground facts and their checked unfoldings may seed them. -/
private def AlignmentContext.wideExtensions (ctx : AlignmentContext)
    (ground : Array Fact) (unfoldings : Array Source) : MetaM (Array Source) := do
  let lemmas : Array Lemma := ground.filterMap (fun fact => do
      let proof ← fact.proof?
      let deriv := if fact.role == .negatedConjecture then DTr.leaf Export.Internal.negatedGoalLabel
        else ctx.labels.getD fact.name (.leaf fact.name.toString)
      return ⟨⟨proof, fact.statement, deriv⟩, #[]⟩) ++
    unfoldings.filterMap fun source => do
      return ⟨⟨← source.proof?, source.statement, .leaf source.name.toString⟩, #[]⟩
  if lemmas.isEmpty then return #[]
  -- Use the same representation of sets as premise collection.
  withOptions (fun options => options.setBool
      `vampire.opaqueSets !(vampire.irSetsAsPredicates.get options)) do
    let aligned ← try
      Export.DefinitionAlignment.extend lemmas
        (FailureReport.stage ctx.report? ctx.route .inverseDiscovery) ctx.plan
    catch _ => pure #[]
    let coercions ← try Export.CoercionNormalization.extend lemmas catch _ => pure #[]
    return (aligned ++ coercions).map Source.ofLemma

def AlignmentContext.discover (ctx : AlignmentContext) (problem : Problem) :
    MetaM (Array Source) := do
  let options ← getOptions
  let wide := ctx.profile == .wide
  let grind := SourceNormalization.unfoldMode options == .grind
  let normalize (sources : Array Source) : MetaM (Array Source) := do
    if !grind then return sources
    sources.mapM fun source => do
      let statement ← try SourceNormalization.unfoldReducible source.statement catch _ => pure source.statement
      return { source with statement }
  let ground := problem.facts.filter (·.tyParams.isEmpty)
  let facts := ground.map fun fact => ({ name := fact.name, statement := fact.statement } : Source)
  if ctx.profile == .base then
    -- The reduced retry only follows definitions requested by the goal.
    let budget ← Export.SearchBudget.create 1000
    let extra ← budget.run do
      normalize (← Instances.equationClosure facts (limit := 8) (propositions := true)
        (realize := false) (onlyDefinitions? := some ctx.plan.requested))
    return extra.getD #[]

  -- Discovery order matters. Each pass can expose operations for the next.
  let unfoldings ← Instances.instanceUnfoldings facts
  let memberships ← if vampire.irSetsAsPredicates.get options then pure #[]
    else Instances.membershipUnfoldings facts
  let initial := unfoldings ++ memberships
  let extra ← if wide then ctx.wideExtensions ground initial else pure #[]
  let extensions := initial ++ extra
  let observations := facts ++ extensions
  let definitionEquations ← if wide && vampire.irDefinitionEquations.get options then do
      let goals := ground.filterMap fun fact =>
        if fact.role == .negatedConjecture then some ({ name := fact.name, statement := fact.statement } : Source)
        else none
      Instances.definitionEquations observations goals
    else pure #[]
  let followEquations := vampire.irEquationClosure.get options
  let closure ← if grind || followEquations then
      Instances.equationClosure (observations ++ definitionEquations)
        (propositions := grind) (realize := wide)
    else pure #[]
  trace[vampire] "vampire: {extra.size} definition alignment and coercion facts, \
    {unfoldings.size} instance unfoldings, {memberships.size} membership \
    unfoldings, {definitionEquations.size} definition equations, {closure.size} equation closure facts"
  -- `grind` mode: class operations at concrete instances with inline fields,
  -- which no definition's equation lemma covers.
  let fields ← if !grind then pure #[] else do
    let equations ← UnfoldingPlan.fieldEquations ((facts ++ closure).map (·.statement))
    pure <| equations.mapIdx fun i (statement, proof) =>
      ({ name := Name.mkSimple s!"field_equation_{i}", statement, proof? := some proof } : Source)
  trace[vampire] "vampire: {fields.size} field equations"
  -- Polymorphic equations need the original binders, which the ground
  -- observations above deliberately omit.
  let polymorphic ← if wide && followEquations then
      Instances.polymorphicEquations problem.facts ctx.fixedLevels
    else pure #[]
  normalize (extensions ++ definitionEquations ++ closure ++ fields ++ polymorphic)

end VampireHammer.IR
