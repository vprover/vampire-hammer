import VampireHammer.Backend.Common
import VampireHammer.Lemma
import VampireHammer.StrictTactic

/-!
The single `grind` fallback boundary.

Stored clause parents are temporarily converted to ordinary formulas. Source
facts and the canonical clause proofs are hidden where possible so `grind`
proves the individual reported step from its parents. The main reconstruction
entry point alone decides when a failed direct handler reaches this fallback.
-/

namespace VampireHammer.Backend

open Lean Meta Elab Tactic

register_option vampire.grindMaxHeartbeats : Nat := {
  defValue := 100000
  descr := "Heartbeat limit (in thousands) for each `grind` fallback step; 0 uses only the enclosing limit"
}
open VampireHammer.ClauseMeta
open Internal

/-- Add `w : T.type := Classical.choice T.property` for every local
`T : NonemptyType` of the goal, and every hypothesis `h : ∀ x : T.type, …`
instantiated at these witnesses (`h w`, as far as the leading binders are
witnessed sorts). `grind` neither destructs `Nonempty` nor instantiates a
universal without a ground term to match, so a ground contradiction between
universal clauses (`∀ x, ¬q x`, `∀ x, p x ∨ q x`, `∀ x, ¬p x`) needs both. -/
def withNonemptyWitnesses (goal : MVarId) : MetaM (Option MVarId) := goal.withContext do
  let mut goal := goal
  let mut witnesses : Array Expr := #[]
  let hypotheses ← (← getLCtx).decls.toArray.filterMapM fun
    | some decl => do
      if decl.isImplementationDetail then return none
      return if ← isProp decl.type then some decl.toExpr else none
    | none => pure none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars decl.type)
    let .const ``NonemptyType [u] := type | continue
    let carrier := mkApp (.const ``NonemptyType.type [u]) decl.toExpr
    let property ← mkExpectedTypeHint (← mkAppM ``Subtype.property #[decl.toExpr])
      (← mkAppM ``Nonempty #[carrier])
    let witness ← mkAppOptM ``Classical.choice #[carrier, property]
    let (w, next) ← (← goal.assert (decl.userName.appendAfter "_witness") carrier witness).intro1P
    goal := next
    witnesses := witnesses.push (.fvar w)
  if witnesses.isEmpty then return none
  let instances ← goal.withContext do
    let mut instances := #[]
    for h in hypotheses do
      let mut type ← instantiateMVars (← inferType h)
      let mut proof := h
      let mut applied := false
      repeat
        let .forallE _ domain body _ := type | break
        let some w ← witnesses.findM? fun w => do isDefEq domain (← inferType w) | break
        type := body.instantiate1 w
        proof := mkApp proof w
        applied := true
      if applied then instances := instances.push (type, proof)
    return instances
  for (type, proof) in instances do
    let (_, next) ← (← goal.assert `vampireWitnessInstance type proof).intro1P
    goal := next
  return some goal

/-- Prove a fallback rule over temporary ordinary-formula parents.

Before CNF, parents already use their raw parser formulas. After a
`cnf_transformation`, only clause-form parents are converted here before
invoking `grind`; `reconstructDerivedBody` returns the result to clause form.

Calculus handlers apply Vampire's recorded substitutions directly, including
quantified AVATAR components. This fallback uses ordinary `grind` only when
no direct handler accepts the reported inference. Stored proof-DAG nodes
remain in their ordered `Clause.Holds` representation. -/
def fallbackToGrind (input : RuleInput) : MetaM Expr := do
  trace[vampire.replay] "fallback to `grind` for {input.target}"
  unless input.sourceProof?.isNone do
    throwError "internal error: attempted to reconstruct the input step `{input.step.name}` with `grind`"
  withFormulaParents input.parents 0 #[] fun _formulaParents => do
    -- Hide the source facts (a proof-local Skolem `let` depending on one keeps
    -- it visible) and the canonical clause-form parents, which must not be
    -- visible to `grind` alongside their ordinary formula counterparts.
    let clauseParents := input.parents.filterMap fun parent =>
      if parent.clauseForm then parent.proof.fvarId? else none
    let goalExpr ← mkGoalWithout input.target (input.sourceFVars ++ clauseParents)
    -- One hard step must not consume the whole elaboration budget.
    let limit := vampire.grindMaxHeartbeats.get (← getOptions)
    let grindOn (goal : MVarId) := do VampireHammer.runTacticStrict goal (← `(tactic| grind))
    -- If `grind` fails, retry with witnesses of the nonempty sorts.
    -- Vampire normalizes the orientation of equations, also under binders
    -- (`fool_elimination` turns `P (λx. x = c)` into `P (λy. c = y) = $true`),
    -- which `grind` does not see through. `eq_comm` is a permutation lemma, so
    -- `simp` orients both sides the same way.
    let orientation := do
      VampireHammer.runTacticStrict goalExpr
        (← `(tactic| (simp_all only [eq_comm, eq_iff_iff, iff_true, true_iff]; try grind)))
    -- If `grind` fails, retry with witnesses of the nonempty sorts, then with
    -- equations oriented uniformly.
    -- Each attempt may exhaust the step's heartbeats, which `try` does not
    -- catch: that is a failure of the attempt, not of the whole replay.
    let attempt {β : Type} (x : MetaM β) (handler : Exception → MetaM β) : MetaM β :=
      tryCatchRuntimeEx x fun error => do
        if error.isInterrupt then throw error
        handler error
    let grind : MetaM (List MVarId × Term.State) := do
      let saved ← saveState
      attempt (grindOn goalExpr) fun error => do
        saved.restore
        if let some goal ← withNonemptyWitnesses goalExpr then
          trace[vampire.replay] "retrying `grind` with witnesses of the nonempty sorts"
          if let some result ← attempt (some <$> grindOn goal) fun _ => do saved.restore; pure none then
            return result
        trace[vampire.replay] "retrying with equations oriented uniformly"
        attempt (do
          let (remaining, state) ← orientation
          unless remaining.isEmpty do throw error
          return (remaining, state))
          fun _ => do
            saved.restore
            -- A failed attempt's traces are rolled back: name the step here.
            throwError "`grind` fallback failed for step `{input.step.name}` ({input.step.inference?.map (·.rule) |>.getD "?"}) proving{indentExpr input.target}\n{error.toMessageData}"
    let (remaining, _) ← if limit == 0 then grind else do
      -- Never extend the enclosing limit: cap the step at what is left of it.
      let context ← readThe Core.Context
      let used := (← IO.getNumHeartbeats) - context.initHeartbeats
      let stepLimit := if context.maxHeartbeats == 0 then limit * 1000
        else max 1 (min (limit * 1000) (context.maxHeartbeats - used))
      withTheReader Core.Context (fun context => { context with maxHeartbeats := stepLimit })
        (withCurrHeartbeats grind)
    unless remaining.isEmpty do
      throwError "`grind` left goals while replaying a Vampire step"
    let proof ← instantiateMVars (.mvar goalExpr)
    -- Tactics may unfold the proof-local lets while assigning their goal.
    -- Check that result with unfolding enabled, then state it at the original
    -- parser type. Ordinary clause rules deliberately keep named predicates
    -- and Skolem functions folded; comparing an expanded tactic result under
    -- that restricted configuration would otherwise reject a valid proof.
    let some proof ← withConfig (fun config => { config with zetaDelta := true }) <|
        asExpectedType proof input.target
      | throwError "fallback proof for `{input.step.name}` has the wrong result type"
    pure proof

end VampireHammer.Backend
