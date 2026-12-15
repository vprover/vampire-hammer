import VampireHammer.Export.SearchBudget

/-! Quantified forms of selected properties at the stages of an observed
composition. Vampire still has to combine the component laws. -/

namespace VampireHammer.Export.CompositionLaws

open Lean Meta

private partial def collectStages (input body : Expr) (remaining : Nat) :
    MetaM (Option (Array Expr)) := do
  if body == input then return some #[]
  if remaining == 0 then return none
  if body.isAppOf ``Function.comp then
    let some body ← unfoldDefinition? body | return none
    return ← collectStages input body.headBeta (remaining - 1)
  let (function, argument) ← match body with
    | .app function argument => pure (function, argument)
    | .proj name index argument =>
      withLocalDeclD `value (← inferType argument) fun value => do
        let function ← mkLambdaFVars #[value] (.proj name index value)
        pure (function, argument)
    | _ => return none
  if function.containsFVar input.fvarId! then return none
  let some stages ← collectStages input argument (remaining - 1) | return none
  return some (stages.push function)

/-- Reject primitive connectives, local predicates, and ordinary goals before
trying optional premise elaboration. The last argument must be a composition. -/
def candidateHead? (target : Expr) : MetaM (Option Name) := do
  let .app property function := target.consumeMData | return none
  let .const head _ := property.getAppFn | return none
  unless function.isLambda || function.isAppOf ``Function.comp do return none
  unless (← getEnv).find? head |>.any (·.isDefinition) do return none
  return some head

/-- Admit nested unary applications only. The component functions themselves
may be partially applied, but none may depend on the input except through
the preceding component. -/
def stages? (target : Expr) : MetaM (Option (Array Expr)) := do
  if target.hasMVar then return none
  let f := target.appArg!
  let .forallE _ domain _ _ ← whnfR (← inferType f) | return none
  withLocalDeclD `input domain fun input => do
    let body := (mkApp f input).headBeta
    let some stages ← collectStages input body 6 | return none
    if stages.size < 2 then return none
    return some stages

/-- Unfold a unary-map property to a quantified proposition. Substitution of
a normalized composition is by beta reduction, with a final defeq check. -/
private def expand? (target : Expr) (replacement? : Option Expr := none) :
    MetaM (Option Expr) :=
  withoutModifyingState <| withTransparency .default do
    let shape ← match replacement? with
      | none => whnf target
      | some replacement =>
        withLocalDeclD `map (← inferType target.appArg!) fun map => do
          let shape ← whnf (mkApp target.appFn! map)
          Core.betaReduce (shape.replaceFVar map replacement)
    unless shape.isForall && !shape.hasMVar do return none
    if ← isDefEq shape target then return some shape
    return none

/-- The selected premise must conclude the same property. Only the literal
bounded telescope is scanned, without opening other predicates. -/
def isPropertyFact (head : Name) (type : Expr) : Bool := Id.run do
  let mut body := type.consumeMData
  for _ in [:12] do
    let .forallE _ _ tail _ := body | break
    body := tail.consumeMData
  return body.isAppOf head

private def specializedProof? (head : Name) (type : Expr) (fact : Lemma) : MetaM (Option Expr) :=
  withoutModifyingState do
    unless isPropertyFact head fact.type do return none
    let levels ← fact.params.mapM fun _ => mkFreshLevelMVar
    let fact := fact.instantiateLevelParamsArray levels
    let (args, _, conclusion) ← forallMetaTelescope fact.type
    unless ← isDefEq conclusion type do return none
    let proof ← instantiateMVars (mkAppN fact.proof args)
    if proof.hasMVar then return none
    return some proof

/-- Each distinct stage needs a matching selected source. No extra premises
or instances are solved to manufacture a component proof. -/
def prepare? (head : Name) (target : Expr) (stages : Array Expr) (facts : Array Lemma) :
    MetaM (Option (Expr × Array Lemma)) := do
  let budget ← SearchBudget.create 1000
  return (← budget.run <| withoutModifyingState do
    if (← facts.findSomeM? (specializedProof? head target)).isSome then return none
    let .forallE _ domain _ _ ← whnfR (← inferType target.appArg!) | return none
    let normalized ← withLocalDeclD `input domain fun input =>
      mkLambdaFVars #[input] (stages.foldl (fun arg f => (mkApp f arg).headBeta) input)
    let some exposed ← expand? target normalized | return none
    let mut laws := #[]
    for (f, i) in stages.toList.eraseDups.toArray.zipIdx do
      let type ← mkAppM head #[f]
      if type.hasMVar || type.getAppNumArgs != target.getAppNumArgs then return none
      let some proof ← facts.findSomeM? (specializedProof? head type) | return none
      let some statement ← expand? type | return none
      unless ← isDefEq (← inferType proof) statement do return none
      let proof ← mkExpectedTypeHint proof statement
      check proof
      laws := laws.push ⟨⟨proof, statement, .leaf s!"selected_composition_stage_{i}"⟩, #[]⟩
    return some (exposed, laws)).join

end VampireHammer.Export.CompositionLaws
