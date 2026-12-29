import VampireHammer.IR.Saturation
import VampireHammer.IR.DependentTypingGuards
import VampireHammer.Export.Inhabitation
import VampireHammer.Export.SearchBudget

/-! Extend a checked export using the selected premises and the goal.

Try instances against the checked goal and premises. If the observations
cannot ground a selected dependent pair, try typing guards shared by the
unresolved premises and the goal. A model can also guide reductions of
applications in the rendered problem. Each new assertion carries a Lean proof.
-/

namespace VampireHammer.IR.TargetedEnrichment

open Lean Meta

private partial def opaqueConclusion (sig : Signature) (body : Tm) : Bool :=
  match body.getAppFnArgs with
  | (.builtin .all _, #[.lam _ body]) => opaqueConclusion sig body
  | (.builtin .imp _, #[_, body]) => opaqueConclusion sig body
  | (.const id _, _) => sig.consts[id]?.any (·.opaqueApplication)
  | _ => false

private def collectCore (problem : Problem) (selected : Array Source) (rejected : Std.HashSet Name)
    (fixedLevels : List Name) (model? : Option (Output × String)) (instancesOnly : Bool) : MetaM (Array Source) := do
  let options ← getOptions
  let specialize := vampire.irInstances.get options
  let align := !instancesOnly && vampire.irAlignDefinitions.get options
  let guarded := !instancesOnly && vampire.irDependentTypingGuards.get options
  unless specialize || align || guarded do return #[]
  let ofFact (fact : Fact) : Source :=
    { name := fact.name, role := fact.role, statement := fact.statement, proof? := fact.proof? }
  let goals := problem.facts.filterMap fun f => if f.role == .negatedConjecture then some (ofFact f) else none
  let others := problem.facts.filterMap fun f => if f.role == .axiom then some (ofFact f) else none
  let observations := goals ++ others.extract 0 24
  let (represented, hidden) := problem.facts.foldl
    (init := (({} : Std.HashSet Name), ({} : Std.HashSet Name))) fun (represented, hidden) fact =>
      (represented.insert fact.name,
        if opaqueConclusion problem.sig fact.body then hidden.insert fact.name else hidden)
  let budget ← Export.SearchBudget.create 1200
  let mut extras := #[]
  let mut guardCandidates := #[]
  let mut seen := problem.facts.foldl (fun seen fact => seen.insert fact.statement) ({} : Std.HashSet Expr)
  let mut names := problem.facts.foldl (fun seen fact => seen.insert fact.name) ({} : Std.HashSet Name)
  for source in selected do
    if extras.size >= 8 || (← budget.exhausted) then break
    unless source.role == .axiom && source.proof?.isSome do continue
    let absent := !represented.contains source.name && !seen.contains source.statement &&
      !source.statement.isConstOf ``True &&
      !source.statement.eq?.any (fun (_, a, b) => a == b)
    let unresolved ← if rejected.contains source.name || hidden.contains source.name || absent then pure true
      else if !source.statement.consumeMData.isForall then pure false
      else pure <| (← budget.run (Instances.unrepresentableBinders source.statement)).any (!·.isEmpty)
    unless unresolved do continue
    let some candidates ← budget.run (do
      let observed := observations.filter (·.name != source.name) ++ extras
      let heads := observed.foldl (init := ({} : Std.HashSet Name)) fun heads source =>
        source.statement.getUsedConstants.foldl (·.insert ·) heads
      let instances ← if specialize then
          Instances.specializeAgainst source observed fixedLevels (typeFallback := rejected.contains source.name)
        else pure #[]
      let instances := instances.filter fun instance_ =>
        instance_.proof?.isSome && !seen.contains instance_.statement
      let equations ← if align then
          Instances.definitionEquations (#[source] ++ instances) goals (limit := 2) (select := heads.contains)
        else pure #[]
      return (instances, equations)) | continue
    let (instances, equations) := candidates
    if guarded && instances.isEmpty then guardCandidates := guardCandidates.push source
    for extra in instances ++ equations do
      if extras.size >= 8 then break
      unless extra.proof?.isSome && !seen.contains extra.statement do continue
      let name := source.name.appendAfter s!"_targeted_{extras.size}"
      unless names.contains name do
        extras := extras.push { extra with name }
        seen := seen.insert extra.statement
        names := names.insert name
  if !guardCandidates.isEmpty && extras.size < 8 then
    if let some guards ← budget.run (DependentTypingGuards.targeted guardCandidates goals) then
      let fresh := guards.filter fun source =>
        source.proof?.isSome && !seen.contains source.statement
      -- A copied goal and its forward rules belong to the same guard encoding.
      if extras.size + fresh.size <= 8 && fresh.all (fun source => !names.contains source.name) then
        extras := extras ++ fresh
  if let some (output, stdout) := model? then
    if align && vampire.irDefinitionEquations.get options && vampire.irSaturationRefinement.get options &&
        extras.size < 8 then
      if let some reductions ← budget.run (Saturation.equations problem output stdout (8 - extras.size)) then
        extras := extras ++ reductions.filter fun r =>
          !extras.any (fun e => e.name == r.name || e.statement == r.statement)
  return extras

/-- Use checked observations in goal-first order to recover connections
for selected premises that were rejected, opaque or still need grounding. -/
def collect (problem : Problem) (selected : Array Source) (rejected : Std.HashSet Name)
    (fixedLevels : List Name) (model? : Option (Output × String) := none)
    (instancesOnly := false) : MetaM (Array Source) := do
  unless vampire.onlyFacts.get (← getOptions) do
    return ← collectCore problem selected rejected fixedLevels model? instancesOnly
  let roots := selected.flatMap (fun s => #[s.statement] ++ s.proof?.toArray) ++
    problem.facts.flatMap (fun f => #[f.statement] ++ f.proof?.toArray)
  withErasedFVars (← Export.Internal.onlyExcludedProofs roots) <|
    collectCore problem selected rejected fixedLevels model? instancesOnly

end VampireHammer.IR.TargetedEnrichment
