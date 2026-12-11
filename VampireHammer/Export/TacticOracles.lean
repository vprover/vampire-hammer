import Lean
import VampireHammer.Lemma
import VampireHammer.AttributeLemmas

/-!
# Tactic oracles

Some library knowledge lives in metaprograms rather than lemmas: `positivity`
proves `0 < t`, `0 ≤ t` and `t ≠ 0` by its extensions, `norm_num` decides
numeral propositions. Such a tactic is a fact oracle: it is tried on
candidate propositions about the problem's own terms, under a small heartbeat
budget, and every proposition it proves becomes a fact whose proof Lean has
already checked.

The tactics are parsed when they are used, so this module does not depend on
mathlib: without the tactic in the environment, nothing is tried.
-/

open Lean Meta Elab Tactic

register_option vampire.tacticOracles : Bool := {
  defValue := true
  descr := "Add facts proved by `positivity` (`0 < t`, `0 ≤ t`, `t ≠ 0`) and `norm_num` (closed numeral propositions) about the problem's terms, when those tactics exist"
}
register_option vampire.tacticOracleLimit : Nat := {
  defValue := 12
  descr := "Maximum facts added by tactic oracles"
}
register_option vampire.tacticOracleHeartbeats : Nat := {
  defValue := 20000
  descr := "Heartbeats (as for maxHeartbeats) for one tactic oracle attempt"
}

namespace VampireHammer.Export.TacticOracles

def labelPrefix : String := "oracle "

/-- The tactic named `text`, if the environment can parse it. -/
private def tacticSyntax? (text : String) : MetaM (Option Syntax) := do
  match Parser.runParserCategory (← getEnv) `tactic text with
  | .ok stx => return some stx
  | .error _ => return none

/-- A proof of `goal` by `tactic` within the oracle budget, or `none`. -/
private def prove? (tactic : Syntax) (goal : Expr) : TacticM (Option Expr) := do
  Core.checkSystem "tactic oracles"
  let start ← IO.getNumHeartbeats
  let caller ← readThe Core.Context
  let cap := vampire.tacticOracleHeartbeats.get caller.options * 1000
  let remaining := caller.initHeartbeats + caller.maxHeartbeats - start
  if caller.maxHeartbeats != 0 && remaining == 0 then return none
  let maxHeartbeats := if caller.maxHeartbeats == 0 then cap
    else if cap == 0 then remaining else min cap remaining
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let proof ← withTheReader Core.Context
        (fun c => { c with initHeartbeats := start, maxHeartbeats }) do
          withoutRecover do
            let mvar ← mkFreshExprSyntheticOpaqueMVar goal
            let remaining ← Tactic.run mvar.mvarId! (evalTactic tactic)
            unless remaining.isEmpty do throwError "oracle left goals"
            Core.checkSystem "tactic oracle"
            instantiateMVars mvar
      if proof.hasMVar || proof.hasSorry then
        saved.restore
        return none
      -- Keep the environment changes (auxiliary lemmas), drop the rest.
      let env ← getEnv
      saved.restore
      setEnv env
      return some proof)
    fun ex => do
      saved.restore
      if ex.isInterrupt then throw ex
      Core.checkSystem "tactic oracles"
      trace[vampire.premises] "Oracle failed on {goal}: {ex.toMessageData}"
      return none

/-- Whether `e` is closed and mentions a numeral. -/
private def closedNumeral (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars && (e.find? fun subterm =>
    match subterm with
    | .lit (.natVal _) => true
    | _ => false).isSome

/-- The facts that the oracles prove about the terms of `lemmas`. -/
def collect (lemmas : Array Lemma) : TacticM (Array Lemma) := do
  let options ← getOptions
  unless vampire.tacticOracles.get options do return #[]
  let limit := vampire.tacticOracleLimit.get options
  if limit == 0 then return #[]
  let positivity? ← tacticSyntax? "positivity"
  let normNum? ← tacticSyntax? "norm_num"
  if positivity?.isNone && normNum?.isNone then return #[]
  let mut terms : Array Expr := #[]
  for lemma in lemmas do
    terms ← AttributeLemmas.anchors (← instantiateMVars lemma.type) terms (includeEq := normNum?.isSome)
  let stated := lemmas.map (·.type)
  let mut result : Array Lemma := #[]
  let mut tried := 0
  for term in terms do
    if result.size ≥ limit || tried ≥ 48 then break
    if term.hasMVar then continue
    if ← isProp term then
      -- A closed numeral proposition (`2 ≤ 5`, `(3 : ℝ) ≠ 0`): decided by
      -- `norm_num`, either way.
      let some normNum := normNum? | continue
      unless closedNumeral term do continue
      tried := tried + 1
      for goal in [term, mkNot term] do
        if stated.contains goal || result.any (·.type == goal) then continue
        if let some proof ← prove? normNum goal then
          result := result.push ⟨⟨proof, goal, .leaf s!"{labelPrefix}norm_num"⟩, #[]⟩
          break
      continue
    -- A term of an ordered type with a zero: its sign by `positivity`.
    let some positivity := positivity? | continue
    -- Only compound terms of the problem: a variable has no sign to find,
    -- and a closed numeral's is a numeral fact.
    if term.isFVar || !term.hasFVar then continue
    let type ← instantiateMVars (← inferType term)
    if type.isSort || (← isProp type) then continue
    let some zero ← (try some <$> mkNumeral type 0 catch _ => pure none) | continue
    let some lt ← (try some <$> mkAppM ``LT.lt #[zero, term] catch _ => pure none) | continue
    tried := tried + 1
    let mut candidates := #[lt]
    if let some le ← (try some <$> mkAppM ``LE.le #[zero, term] catch _ => pure none) then
      candidates := candidates.push le
    if let some ne ← (try some <$> mkAppM ``Ne #[term, zero] catch _ => pure none) then
      candidates := candidates.push ne
    let mut provedLt := false
    for goal in candidates do
      if result.size ≥ limit then break
      -- `0 < t` implies the others; `t ≠ 0` is still worth a fact, as the
      -- prover does not know the order's laws.
      if provedLt && goal.isAppOf ``LE.le then continue
      if let some proof ← prove? positivity goal then
        if goal.isAppOf ``LT.lt then provedLt := true
        unless stated.contains goal || result.any (·.type == goal) do
          result := result.push ⟨⟨proof, goal, .leaf s!"{labelPrefix}positivity"⟩, #[]⟩
  trace[vampire.premises] "Tactic oracle facts: {result.map (·.type)}"
  return result

end VampireHammer.Export.TacticOracles
