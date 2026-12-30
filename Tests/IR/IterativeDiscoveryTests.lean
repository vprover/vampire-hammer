import VampireHammer

open Lean Meta Elab Tactic VampireHammer.IR

namespace IterativeDiscoveryTests

class Ops (α : Type) where
  value : α

instance : Ops Nat := ⟨0⟩
instance : Ops Bool := ⟨false⟩
axiom f {α : Type} [Ops α] : α → α
axiom g {α : Type} [Ops α] : α → α
axiom h {α : Type} [Ops α] : α → α
axiom fg {α : Type} [Ops α] (x : α) : f x = g x
axiom gh {α : Type} [Ops α] (x : α) : g x = h x
axiom last {α : Type} [Ops α] (x : α) : h x = x
axiom observed : f 0 = 0
axiom other : f false = false

private def source (name : Name) : MetaM Source := do
  return { name, statement := (← getConstInfo name).type, proof? := some (mkConst name) }

-- Keep a general law alongside the instances reached from the original
-- problem. The new occurrence of g must not start a second matching round.
set_option vampire.irInstanceMode "specialize" in
run_meta do
  let rules ← #[``fg, ``gh].mapM source
  let inputs := #[← source ``observed, ← source ``other] ++ rules
  let result ← ExportProfile.wide.normalizeInstances inputs [] (fun _ => true)
  unless (result.extract 0 inputs.size).map (·.statement) == inputs.map (·.statement) do
    throwError "instance specialization changed an original premise"
  let extra := result.extract inputs.size result.size
  let copies := extra.filter fun s => s.proof?.any (·.getAppFn.isConstOf ``fg)
  unless copies.size == 2 && !extra.any (fun s => s.proof?.any (·.getAppFn.isConstOf ``gh)) do
    throwError "expected exactly the two observed instances of fg"
  for copy in copies do
    let some proof := copy.proof? | throwError "missing specialization proof"
    check proof
    unless ← isDefEq (← inferType proof) copy.statement do throwError "invalid instance"
  let compact ← ExportProfile.focused.normalizeInstances inputs [] (fun _ => true)
  unless compact.size == 5 && compact.back!.name == ``gh &&
      !compact.any (·.name == ``fg) && copies.all (fun c => compact.any (·.statement == c.statement)) do
    throwError "expected only direct matches in the focused export"
  let skipped ← ExportProfile.wide.normalizeInstances inputs [] (fun _ => false)
  unless skipped.size + 2 == result.size do throwError "specialized an unselected law"

run_meta do
  let rules ← #[``last, ``gh, ``fg].mapM source
  let seed ← source ``observed
  let seeds := #[seed, seed]
  let full ← Discovery.run rules seeds []
  let heads := full.facts.filterMap fun f => f.proof?.bind (·.getAppFn.constName?)
  unless heads == #[``fg, ``gh, ``last] do throwError "expected three successive matches, got {heads}"
  for fact in full.facts do
    let some proof := fact.proof? | throwError "missing proof"
    check proof
    unless ← isDefEq (← inferType proof) fact.statement do throwError "invalid instance"
  for (limits, expected) in ([
      ({depth := 2}, 2), ({facts := 1}, 1), ({tasks := 1}, 0),
      ({nodes := 1}, 0), ({heartbeats := 0}, 0)] : List (Discovery.Limits × Nat)) do
    let result ← Discovery.run rules seeds [] limits
    unless result.facts.size == expected && result.tasks ≤ limits.tasks do throwError "budget violation"
  let capped ← Discovery.run rules (seeds.push (← source ``other)) [] {perPremise := 1}
  unless capped.facts.size == 3 do throwError "per-premise limit"
  let invalid := { (← source ``fg) with proof? := some (mkConst ``last) }
  unless (← Discovery.run #[invalid] seeds []).facts.isEmpty do throwError "bad proof accepted"

-- A generated equation can predate the match that makes it useful.
-- A disjoint instance of the same head must not consume the rule budget.
axiom link : g 0 = h 0
axiom linkBool : g false = h false

run_meta do
  let goal := { (← source ``observed) with role := .negatedConjecture }
  let noise ← source ``other
  let rules ← #[``fg, ``last].mapM source
  let seeds := #[noise, ← source ``linkBool, ← source ``link, goal]
  let relevant ← Discovery.run rules seeds []
  let heads := relevant.facts.filterMap fun f => f.proof?.bind (·.getAppFn.constName?)
  unless heads == #[``fg, ``last] do
    throwError "expected fg to activate the Nat link and then last, got {heads}"
  for fact in relevant.facts do
    unless fact.statement.getUsedConstants.contains ``Nat do
      throwError "unrelated Bool operation started a chain"
  let tight ← Discovery.run rules seeds [] {perPremise := 1, facts := 1}
  unless tight.facts.size == 1 && tight.facts[0]!.statement.getUsedConstants.contains ``Nat do
    throwError "a background fact displaced the goal"
  let localPlan : Discovery.Planning := {
    plan := {}, labels := ({} : Std.HashMap Name VampireHammer.DTr).insert noise.name (.leaf "lctxLem h") }
  let both ← Discovery.run rules seeds [] (planning? := some localPlan)
  unless both.facts.size == 4 do throwError "a selected local hypothesis must start its own chain"

-- The second match is possible only after extracting the equation of wrap.
noncomputable def wrap {α : Type} [Ops α] (x : α) := h x
axiom bridge {α : Type} [Ops α] (x : α) : f x = wrap x

run_meta do
  let rules ← #[``last, ``bridge].mapM source
  let seeds := #[← source ``observed]
  let result ← Discovery.run rules seeds []
  unless result.facts.any (fun s => s.proof?.any (·.getAppFn.isConstOf ``last)) do
    throwError "definition did not trigger specialization: {result.facts.map (·.statement)}"
  let limited ← Discovery.run rules seeds [] {depth := 2}
  unless limited.facts.size == 2 do throwError "expected bridge and its equation"

-- No dictionary prefix is visible at the goal until both wrappers open.
axiom hidden {α : Type} [Ops α] : α → Prop
def inside (x : Nat) : Prop := hidden x
def outside (x : Nat) : Prop := inside x
axiom negative : ¬ outside 0
axiom positive : outside 1
axiom hiddenRule {α : Type} [Ops α] (x : α) : hidden x

run_meta do
  let goal := { (← source ``negative) with role := .negatedConjecture }
  let rule ← source ``hiddenRule
  let plan := some ({plan := {}} : Discovery.Planning)
  let r ← Discovery.run #[rule] #[goal] [] (planning? := plan)
  unless r.facts.any (fun s => s.proof?.any (·.getAppFn.isConstOf ``hiddenRule)) do
    throwError "expected unfolding to trigger a fresh match: {r.facts.map (·.statement)}"
  for fact in r.facts do
    unless fact.role == .axiom do throwError "duplicate goal"
    let some proof := fact.proof? | throwError "unproved expansion"
    check proof
    unless ← isDefEq (← inferType proof) fact.statement do throwError "ill-typed expansion"
  let crowded ← Discovery.run #[rule] (#[goal] ++ Array.replicate 8 (← source ``observed))
    [] {tasks := 8} plan
  unless crowded.tasks ≤ 8 && crowded.facts.any (·.statement.getUsedConstants.contains ``inside) do
    throwError "seed observations starved planned unfolding"
  let shallow ← Discovery.run #[rule] #[goal] [] {depth := 1} plan
  unless shallow.facts.size == 1 && shallow.facts[0]!.statement.getUsedConstants.contains ``inside do
    throwError "expected exactly one planned layer"
  let noRules ← Discovery.run #[] #[goal] [] (planning? := plan)
  unless noRules.facts.any (·.statement.getUsedConstants.contains ``hidden) do
    throwError "goal-only expansion stopped early"
  let shared ← Discovery.run #[← source ``positive] #[goal] [] (planning? := plan)
  unless shared.facts.isEmpty do throwError "opened a shared definition"
  let missing ← Discovery.run #[rule] #[{goal with proof? := none}] [] (planning? := plan)
  unless missing.facts.isEmpty do throwError "copied an unproved negation"
  let disabled ← withOptions (vampire.unfoldingPlan.set · false) do
    Discovery.run #[rule] #[goal] [] (planning? := plan)
  unless disabled.facts.isEmpty do throwError "unfolded with planning disabled"

set_option vampire.irAlternativeAttempt false

example : f 0 = 0 := by
  run_tac do
    for enabled in [false, true] do
      let previous ← Core.getMessageLog
      Core.setMessageLog {}
      let messages ← try
        withOptions (vampire.irIterativeDiscovery.set · enabled) do
          evalTactic (← `(tactic| vampire_export only [fg, gh, last]))
        (← Core.getMessageLog).toList.mapM (·.data.toString)
      finally
        Core.setMessageLog previous
      unless messages.any (·.contains "discovery_") == enabled do
        throwError "unexpected export with irIterativeDiscovery={enabled}: {messages}"
  exact observed

end IterativeDiscoveryTests

-- Both features are defaults. They can still be overridden independently.
run_meta do
  let opts : Options := {}
  unless vampire.unfoldMode.get opts == "plan" && vampire.irIterativeDiscovery.get opts do
    throwError "expected planned unfolding and iterative discovery by default"
  unless vampire.unfoldMode.get (vampire.unfoldMode.set opts "grind") == "grind" &&
      !(vampire.irIterativeDiscovery.get (vampire.irIterativeDiscovery.set opts false)) do
    throwError "export overrides did not take effect"
