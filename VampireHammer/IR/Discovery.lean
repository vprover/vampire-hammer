import VampireHammer.IR.Instances
import VampireHammer.UnfoldingPlan
import Lean.Util.NumObjs

open Lean Meta

register_option vampire.irIterativeDiscovery : Bool := {
  defValue := true
  descr := "try bounded premise specialization and planned unfolding after wide alignment"
}

namespace VampireHammer.IR.Discovery

structure Limits where
  facts : Nat := 64
  tasks : Nat := 256
  perPremise : Nat := 4
  depth : Nat := 4
  nodes : Nat := 32000
  heartbeats : Nat := 10000

structure Result where
  facts : Array Source := #[]
  tasks : Nat := 0
  nodes : Nat := 0

private inductive Job where
  | expand (source : Source) (side : UnfoldingPlan.Side)
  | observe (source : Source) (background : Bool := false)
  | specialize (source : Source) (trigger : Source)
  | equations (source : Source)
  deriving Inhabited

/-- Only selected premises can fire. Indexing by constant is a cheap
overapproximation. The instance matcher checks the actual type arguments. -/
private def indexPremises (sources : Array Source) : MetaM (Std.HashMap Name (Array Source)) := do
  let mut index := {}
  for source in sources do
    unless source.role == .axiom && source.proof?.isSome && source.statement.isForall do continue
    unless (← Instances.leadingBinders source.statement).any id do continue
    for head in source.statement.getUsedConstants do
      index := index.insert head ((index.getD head #[]).push source)
  return index

/-- The selected premises supply both sides of the unfolding decision.
Generated equations are observations, never independent reasons to unfold. -/
structure Planning where
  plan : UnfoldingPlan.Plan
  labels : Std.HashMap Name DTr := {}
  /-- Aligned copies of the goal can already expose different operations. -/
  alignedGoals : Std.HashSet Name := {}

private def Planning.side (ctx : Planning) (source : Source) : UnfoldingPlan.Side :=
  if source.role == .negatedConjecture then .local
  else (ctx.labels[source.name]?.map UnfoldingPlan.side).getD .premise

/-- Apply the current decision to a copy. A negated goal can supply an
ordinary premise only when we have a Lean proof of the negation. -/
private def expand (selected : Array Name) (source : Source) : MetaM (Array Source) := do
  let statement ← UnfoldingPlan.apply selected source.statement
  if statement == source.statement || (← UnfoldingPlan.isTautology statement) then return #[]
  return #[{source with statement, role := .axiom}]

/-- Each observation publishes only new dictionary prefixes. A premise
can need more than one operation to determine its type parameters, so
match against all known prefixes for its heads whenever a new one arrives. -/
private def search (premises seeds : Array Source) (fixedLevels : List Name)
    (limits : Limits) (planning? : Option Planning) (budget : Export.SearchBudget) : MetaM Result := do
  let some rules ← budget.run (indexPremises premises) | return {}
  let options ← getOptions
  -- Only a goal-directed run distinguishes roots from background facts.
  -- Callers supplying just observations already chose their own roots.
  let rooted := seeds.any (·.role == .negatedConjecture)
  let isRoot (s : Source) := !rooted || s.role == .negatedConjecture ||
    planning?.any (fun ctx => ctx.side s == .local || ctx.alignedGoals.contains s.name)
  let planning? := if vampire.unfoldingPlan.get options then planning? else none
  if rules.isEmpty && planning?.isNone then return {}
  let mut context := planning?.map (fun ctx => premises.map fun s => (s.statement, ctx.side s))
    |>.getD #[]
  let mut plan := (planning?.map (·.plan)).getD {}
  let mut frontier : Array (Nat × Job) := #[]
  let mut index : Instances.ApplicationIndex := {}
  let mut proofs : Std.HashSet Expr := {}
  let mut seen : Std.HashSet Expr := {}
  let mut names : Std.HashSet Name := {}
  let mut counts : Std.HashMap Name Nat := {}
  let mut queue : Array (Nat × Job) := #[]
  let mut cursor := 0
  let mut pending : List (Nat × Job) := []
  let mut background := #[]
  -- Index a dormant fact by each prefix that could connect it. Revisit
  -- it at most once, even when several prefixes become reachable together.
  let mut waiting : Std.HashMap Expr (Array (Nat × Source)) := {}
  let mut awakened : Std.HashSet Nat := {}
  for seed in seeds do
    if planning?.isSome && limits.depth > 0 && seed.role == .negatedConjecture then
      if !context.any (·.1 == seed.statement) then context := context.push (seed.statement, .local)
      if seed.proof?.isSome then frontier := frontier.push (1, .expand seed .local)
    if let some proof := seed.proof? then proofs := proofs.insert proof
    seen := seen.insert seed.statement
    names := names.insert seed.name
    if isRoot seed then
      if queue.size < limits.tasks then queue := queue.push (0, .observe seed)
    else if background.size < limits.tasks then
      background := background.push (0, Job.observe seed true)
  queue := queue ++ background.extract 0 (limits.tasks - queue.size)
  -- Long lists of seeds can otherwise consume every task before the
  -- goal's first planned expansion. Resume the tail when the frontier
  -- and matches triggered by the first batch have been processed.
  let batch := max 1 (limits.tasks / 2)
  let mut deferred := #[]
  if !frontier.isEmpty && queue.size > batch then
    deferred := queue.extract batch queue.size
    queue := queue.extract 0 batch
  let mut result : Result := {}
  let follow := vampire.irEquationClosure.get (← getOptions)
  for _ in [:limits.tasks] do
    if result.facts.size >= limits.facts || (← budget.exhausted) then break
    -- Finish matching first. Resolve once for the whole new layer so
    -- every occurrence sees the same choices, including concrete instances.
    if pending.isEmpty && cursor == queue.size && !frontier.isEmpty then
      let allowance ← Export.SearchBudget.create 3000
      let allowance := { allowance with deadline := min allowance.deadline budget.deadline }
      let some next ← allowance.run (plan.resolve context (rounds := 1)) | break
      plan := next
      if !plan.selected.isEmpty then
        trace[vampire.routes] "discovery unfolding {plan.selected} in {frontier.size} sources"
        queue := frontier
        cursor := 0
      frontier := #[]
    if pending.isEmpty && cursor == queue.size && !deferred.isEmpty then
      queue := deferred
      deferred := #[]
      cursor := 0
    let some (depth, job) := pending.head?.orElse fun _ => queue[cursor]? | break
    if pending.isEmpty then cursor := cursor + 1 else pending := pending.drop 1
    result := {result with tasks := result.tasks + 1}
    let start ← IO.getNumHeartbeats
    let (parent, kind, candidates) ← match job with
      | .expand source _ => do
        let opened ← budget.run (expand plan.selected source)
        pure (source.name, "unfold", opened.getD #[])
      | .observe source dormant =>
        if depth >= limits.depth then continue
        let some apps ← budget.run (Instances.prefixes source.statement) | continue
        let apps := apps.filter (!·.hasMVar)
        -- A shared constant name alone is insufficient: e.g. multiplication
        -- on matrices and multiplication on scalars have different prefixes.
        if dormant && !apps.any index.seen.contains then
          for app in apps do
            waiting := waiting.insert app ((waiting.getD app #[]).push (result.tasks, source))
          continue
        let (updated, fresh) := index.add apps
        index := updated
        let mut scheduled : Std.HashSet Name := {}
        let mut jobs := #[]
        for app in fresh do
          for (id, linked) in waiting.getD app #[] do
            unless awakened.contains id do
              awakened := awakened.insert id
              queue := queue.push (depth, .observe linked)
          waiting := waiting.erase app
          if jobs.size + result.tasks >= limits.tasks then break
          for rule in rules.getD app.getAppFn.constName! #[] do
            if jobs.size + result.tasks >= limits.tasks then break
            if scheduled.contains rule.name then continue
            scheduled := scheduled.insert rule.name
            jobs := jobs.push (depth + 1, Job.specialize rule source)
        pending := jobs.toList
        continue
      | .specialize rule trigger => do
        if counts.getD rule.name 0 >= limits.perPremise then continue
        let ground := rule.statement.getUsedConstants.flatMap (index.byHead.getD · #[])
        let found ← budget.run do
          -- Different observations may canonicalize the same instantiation
          -- along different dictionary paths. Keep the first representative.
          let matches_ ← Instances.specializePrefixes rule (pure ground) fixedLevels limits.perPremise
          let matches_ := matches_.filter fun s => s.proof?.any (!proofs.contains ·)
          if matches_.isEmpty then return #[]
          let aligned ← Instances.canonicalize (#[trigger] ++ matches_)
          return aligned.extract 1 aligned.size
        pure (rule.name, s!"match via {trigger.name}", found.getD #[])
      | .equations source => do
        let found ← budget.run <| Instances.equationClosure #[source] (rounds := 1)
          (limit := 8) (realize := false) (propositions := true) (definitionsOnly := true)
        pure (source.name, "equation", found.getD #[])
    for candidate in candidates do
      if result.facts.size >= limits.facts then break
      let some proof := candidate.proof? | continue
      if proof.hasMVar || candidate.statement.hasMVar || seen.contains candidate.statement then continue
      let nodes ← candidate.statement.numObjs
      if result.nodes + nodes > limits.nodes then continue
      unless (← budget.run do
          check proof
          isDefEq (← inferType proof) candidate.statement) == some true do continue
      if let .specialize .. := job then
        let count := counts.getD parent 0
        if count >= limits.perPremise then break
        counts := counts.insert parent (count + 1)
        proofs := proofs.insert proof
      let mut name := Name.mkSimple s!"discovery_{result.facts.size}_{parent}"
      while names.contains name do name := name.appendAfter "_"
      names := names.insert name
      seen := seen.insert candidate.statement
      let fact := { candidate with name }
      result := {result with facts := result.facts.push fact, nodes := result.nodes + nodes}
      trace[vampire.routes] "{name} {kind} from {parent} depth={depth} nodes={nodes} task allocations={(← IO.getNumHeartbeats) - start}"
      if depth < limits.depth then
        queue := queue.push (depth, .observe fact)
        let side? := match job with
          | .expand _ side => some side
          | .specialize rule _ => planning?.map (·.side rule)
          | _ => none
        if let some side := side? then
          context := context.push (fact.statement, side)
          frontier := frontier.push (depth + 1, .expand fact side)
        if follow then
          unless job matches .expand .. do queue := queue.push (depth + 1, .equations fact)
  trace[vampire.routes] "discovery linked={awakened.size} dormant prefixes={waiting.size}"
  trace[vampire.routes] "discovery tasks={result.tasks} facts={result.facts.size} nodes={result.nodes}"
  return result

/-- All indexing, scheduling and proof checking share a deadline.
A timeout outside an individual job discards only this optional pass. -/
def run (premises seeds : Array Source) (fixedLevels : List Name)
    (limits : Limits := {}) (planning? : Option Planning := none) : MetaM Result := do
  let budget ← Export.SearchBudget.create limits.heartbeats
  -- A slow final match can exhaust its allowance. Leave room inside the
  -- outer deadline to return the already checked facts in that case.
  let start ← IO.getNumHeartbeats
  let reserve := (budget.deadline - start) / 20
  let jobs := { budget with deadline := budget.deadline - reserve }
  let result ← budget.run (search premises seeds fixedLevels limits planning? jobs)
  return result.getD {}

end VampireHammer.IR.Discovery
