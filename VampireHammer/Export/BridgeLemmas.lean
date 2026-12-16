import VampireHammer.Premise
import VampireHammer.Export.SiblingLemmas
import VampireHammer.Export.SearchBudget

/-! Match theorem conclusions to the goal, then discharge their hypotheses
with selected Lean proofs before translation. -/

namespace VampireHammer.Export.BridgeLemmas

open Lean Meta Premise

private partial def goalPatterns (target : Expr) : Array Expr :=
  if target.isAppOfArity ``And 2 || target.isAppOfArity ``Or 2 then
    #[target] ++ goalPatterns target.getAppArgs[0]! ++ goalPatterns target.getAppArgs[1]!
  else if let some (_, lhs, rhs) := target.eq? then
    #[target, lhs, rhs]
  else #[target]

private partial def conclusions (proof : Expr) (parameters : Array Expr) (fuel : Nat) :
    MetaM (Array (Expr × Expr × Array Expr)) := do
  let type ← inferType proof
  let result := #[(proof, type, parameters)]
  if fuel == 0 then return result
  if type.isAppOfArity ``And 2 then
    return result ++
      (← conclusions (← mkAppM ``And.left #[proof]) parameters (fuel - 1)) ++
      (← conclusions (← mkAppM ``And.right #[proof]) parameters (fuel - 1))
  if type.iff?.isSome then
    let directional (projection : Name) := do
      let implication ← mkAppM projection #[proof]
      let .forallE _ domain body _ ← inferType implication | throwError "expected implication"
      let arg ← mkFreshExprMVar domain
      return (mkApp implication arg, body.instantiate1 arg, parameters.push arg)
    return result.push (← directional ``Iff.mp) |>.push (← directional ``Iff.mpr)
  return result

private def hasInstanceBinder : Expr → Bool
  | .forallE _ _ body binder => binder == .instImplicit || hasInstanceBinder body
  | .mdata _ body => hasInstanceBinder body
  | _ => false

/-- Specialize an existing proof at a known proposition. A pointwise
hypothesis such as `h : f ≤ g` can supply `h i : f i ≤ g i` even when
the pointwise order is hidden behind an instance. All data arguments
must be determined by the required proposition. -/
private def instantiateSelectedPremise? (hypothesis statement target : Expr) :
    MetaM (Option Expr) := do
  let statement ← if hypothesis.isFVar && !statement.isForall then whnfD statement
    else pure statement
  unless statement.isForall do return none
  let (parameters, binders, conclusion) ← forallMetaTelescope statement
  unless parameters.size ≤ 16 && (← isDefEq conclusion target) do return none
  for (parameter, binder) in parameters.zip binders do
    let parameter ← instantiateMVars parameter
    unless parameter.isMVar do continue
    unless binder == .instImplicit do return none
    let domain ← instantiateMVars (← inferType parameter)
    if domain.hasMVar then return none
    let .some dictionary ← trySynthInstance domain | return none
    parameter.mvarId!.assign dictionary
  let proof ← instantiateMVars (mkAppN hypothesis parameters)
  return if proof.hasMVar then none else some proof

/-- Match selected hypotheses in binder order. Backtrack if a later hypothesis
needs a different instantiation of an earlier parameter. -/
private partial def discharge (parameters : Array Expr) (index : Nat)
    (hypotheses : Array (Expr × Expr)) (proof : Expr) (usedHypothesis : Bool)
    (requireHypothesis : Bool) (steps : IO.Ref Nat) : MetaM (Option Expr) := do
  if index == parameters.size then
    if requireHypothesis && !usedHypothesis then return none
    return ← AttributeLemmas.closeParameters parameters 0 proof
  let argument ← instantiateMVars parameters[index]!
  if argument.isMVar then
    let type ← instantiateMVars (← inferType argument)
    if ← isProp type then
      for (hypothesis, statement) in hypotheses do
        if (← steps.get) == 0 then break
        steps.modify (· - 1)
        let saved ← saveState
        if ← isDefEq type statement then
          if ← isDefEq argument hypothesis then
            if let some result ← discharge parameters (index + 1) hypotheses proof
                true requireHypothesis steps then
              return some result
        saved.restore
      -- A pending class argument (such as the zero in 0 ≤ b i) can
      -- be fixed by applying a local hypothesis. Only match the same
      -- predicate head while the requested proposition is open.
      if !type.hasMVar || type.getAppFn.isConst then
        for (hypothesis, statement) in hypotheses do
          if (← steps.get) == 0 then break
          if type.hasMVar && !(hypothesis.isFVar &&
              statement.getForallBody.getAppFn.constName? == type.getAppFn.constName?) then continue
          unless hypothesis.isFVar || hasInstanceBinder statement ||
              (statement.isForall && statement.getForallBody.getAppFn.constName? == type.getAppFn.constName?) do
            continue
          steps.modify (· - 1)
          let saved ← saveState
          let budget ← SearchBudget.create 64
          let specialized ← budget.run (instantiateSelectedPremise? hypothesis statement type)
          if let some (some specialized) := specialized then
            argument.mvarId!.assign specialized
            if let some result ← discharge parameters (index + 1) hypotheses proof
                true requireHypothesis steps then
              return some result
          saved.restore
    -- Discovered lemmas must fully discharge their logical premises. Supplied
    -- lemmas can still be useful with some parameters left quantified.
    if requireHypothesis && (← isProp type) then return none
  discharge parameters (index + 1) hypotheses proof usedHypothesis requireHypothesis steps

/-- Match `?outer ∘ ?inner` against the functions written in the goal
`fun x => f (g x)`. Unrestricted unification can unfold `f` first and pick
an internal operation instead, losing the connection to a premise about `f`.
Check the complete conclusion and roll back an incompatible decomposition. -/
private def matchConclusion (candidate pattern : Expr) : MetaM Bool := do
  if candidate.getAppFn.constName? == pattern.getAppFn.constName? then
    for (lhs, rhs) in candidate.getAppArgs.zip pattern.getAppArgs do
      unless lhs.isAppOfArity ``Function.comp 5 && lhs.hasMVar do continue
      let .lam _ _ body _ := rhs.consumeMData | continue
      let .app outer arg := body.consumeMData | continue
      let .app inner input := arg.consumeMData | continue
      unless input.consumeMData == mkBVar 0 && !outer.hasLooseBVars && !inner.hasLooseBVars do
        continue
      let saved ← saveState
      if (← isDefEq lhs.appArg! inner) && (← isDefEq lhs.appFn!.appArg! outer) &&
          (← isDefEq candidate pattern) then return true
      saved.restore
  isDefEq candidate pattern

/-- A supplied instance can indicate how to interpret the carrier of a
second premise. For example, an instance with conclusion `C (OrderDual α)`
suggests using that synonym for `β` in a theorem parameterized by `[C β]`.
Record only direct, unary type synonyms at a class argument. -/
private def classSynonyms (hints : Array Premise) : MetaM (Array (Name × Nat × Name)) := do
  let env ← getEnv
  let mut result := #[]
  for hint in hints do
    let body := (← inferType hint.proof).getForallBody
    let some cls := body.getAppFn.constName? | continue
    for (arg, i) in body.getAppArgs.zipIdx do
      let .app (.const name _) (.bvar _) := arg | continue
      let some (.defnInfo info) := env.find? name | continue
      let .lam _ (.sort _) (.bvar 0) _ := info.value | continue
      unless result.contains (cls, i, name) do result := result.push (cls, i, name)
      if result.size >= 4 then return result
  return result

/-- Prefer the free types of the goal. For instance, an equality over
`Set α` may require an order instance on `α`. -/
private def observedCarriers (goal : Expr) : MetaM (Array Expr) := do
  let types ← IO.mkRef (#[] : Array Expr)
  goal.forEach fun e => do
    unless e.isFVar do return
    if (← types.get).size >= 6 then return
    if (← inferType e).isSort then types.modify (·.push e)
  for arg in goal.getAppArgs do
    if (← types.get).size >= 6 then break
    if arg.isFVar || arg.hasLooseBVars then continue
    if ← isType arg then types.modify (·.push arg)
  types.get

/-- Try the hinted synonym on an observed type. The changed instance can
reverse the arguments of a relation. Check the entire conclusion after
synthesizing its dictionaries and require a complete proof of the goal. -/
private def specializeSynonym (proof goal : Expr) (views : Array (Name × Nat × Name))
    (carriers : Array Expr) (hypotheses : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let (params, binders, concl) ← forallMetaTelescope (← inferType proof)
  if params.size > 24 then return none
  for (p, bi) in params.zip binders do
    unless bi == .instImplicit do continue
    let type ← inferType p
    for (cls, i, name) in views do
      unless type.isAppOf cls do continue
      let some carrier := type.getAppArgs[i]? | continue
      unless carrier.isMVar do continue
      for arg in carriers do
        let budget ← SearchBudget.create 360
        let trial ← budget.run <| withoutModifyingState do
          let wrapped ← mkAppM name #[arg]
          unless ← isDefEq carrier wrapped do return none
          for (a, kind) in params.zip binders do
            unless kind == .instImplicit do continue
            let a ← instantiateMVars a
            unless a.isMVar do continue
            let ty ← instantiateMVars (← inferType a)
            if ty.hasMVar || (← isProp ty) then continue
            if let .some dict ← trySynthInstance ty then a.mvarId!.assign dict
          unless ← isDefEq concl goal do return none
          let some closed ← discharge params 0 hypotheses (mkAppN proof params) false false
            (← IO.mkRef 96) | return none
          unless ← isDefEq (← inferType closed) goal do return none
          check closed
          return some closed
        if let some (some closed) := trial then return some closed
  return none

/-- Recognize the dictionary `⟨fun a b => h.le b a⟩`. The arguments of
the relation are the innermost two binders in swapped order. -/
private def reversesComparison (env : Environment) (entry : InstanceEntry) : Bool := Id.run do
  let some name := entry.globalName? | return false
  let some (.defnInfo d) := env.find? name | return false
  let mk := d.value.getLambdaBody.consumeMData
  unless mk.isAppOfArity ``LE.mk 2 do return false
  let op := mk.appArg!.consumeMData
  unless op.isLambda && op.bindingBody!.isLambda do return false
  let body := op.getLambdaBody.consumeMData
  unless body.isAppOfArity ``LE.le 4 do return false
  return body.appArg! == mkBVar 1 && body.appFn!.appArg! == mkBVar 0

/-- Only use unary identity types already indexed as carriers of LE. The
instance index provides type names, never additional proof premises. -/
private def reversedCarriers : MetaM (Array Name) := do
  let env ← getEnv
  let index ← getGlobalInstancesIndex
  let erased ← getErasedInstances
  let some (.node _ children) := index.root.find? (.const ``LE 1) | return #[]
  let mut out := #[]
  for (key,trie) in children[:min 384 children.size] do
    let .const name 1 := key | continue
    let some (.defnInfo d) := env.find? name | continue
    let .lam _ (.sort _) (.bvar 0) _ := d.value | continue
    let .node _ args := trie
    let some (_, .node entries _) := args.find? (·.1 == .star) | continue
    if entries.any (fun e => !(e.globalName?.any erased.contains) && reversesComparison env e) then
      out := out.push name
    if out.size >= 2 then break
  return out

/-- Look only at the type parameters of unary classes carrying an order
in the selected theorem, including inherited comparisons. -/
private def orderClasses (type : Expr) : MetaM (Array Name) := do
  let mut result := #[]
  let mut t := type
  while t.isForall do
    let binder := t.binderInfo
    let domain := t.bindingDomain!.consumeMData
    t := t.bindingBody!
    unless binder == .instImplicit && domain.isApp && domain.appArg!.isBVar do continue
    let .const cls _ := domain.appFn! | continue
    if result.contains cls || !isStructure (← getEnv) cls then continue
    let carriesOrder := fun n => n == ``LE || n == ``LT
    if carriesOrder cls || (← getAllParentStructures cls).any carriesOrder then
      result := result.push cls
      if result.size >= 4 then break
  return result

/-- Specialize an explicitly supplied theorem on the reversed order of
a type already present in the goal. The typeclass index contributes only
the name of a type synonym. The ordinary elaborator supplies dictionaries
for that type and Lean must check the complete application. -/
def proveByReversedOrder? (target : Expr) (facts : Array Lemma) : MetaM (Option Expr) := do
  if facts.size > 24 || target.hasMVar then return none
  let hints := facts.filter fun fact => fact.proof.isConst && fact.type.isForall
  if hints.isEmpty || hints.size > 4 then return none
  let budget ← SearchBudget.create 1100
  return (← budget.run <| withoutModifyingState <| withNewMCtxDepth do
    let rules ← hints.filterMapM fun hint => do
      let classes ← orderClasses hint.type
      return if classes.isEmpty then none else some (hint, classes)
    if rules.isEmpty then return none
    let aliases ← reversedCarriers
    if aliases.isEmpty then return none
    let carriers ← observedCarriers target
    if carriers.isEmpty then return none
    let hypotheses ← facts.filterMapM fun fact => do
      if !fact.params.isEmpty then return none
      return some (fact.proof, ← inferType fact.proof)
    for (hint, classes) in rules do
      let result ← withoutModifyingState do
        let levels ← hint.params.mapM fun _ => mkFreshLevelMVar
        let proof := (hint.instantiateLevelParamsArray levels).proof
        let views := classes.flatMap fun cls => aliases.map fun name => (cls, 0, name)
        specializeSynonym proof target views carriers hypotheses
      if let some proof := result then
        if !proof.hasMVar && !proof.hasSorry then return some proof
    return none).getD none

private def specialize (proof : Expr) (patterns : Array Expr)
    (hypotheses : Array (Expr × Expr)) (requireHypothesis : Bool) : MetaM (Option Expr) := do
  let (parameters, _, _) ← forallMetaTelescope (← inferType proof)
  if parameters.size > 24 then return none
  let alternatives ← conclusions (mkAppN proof parameters) parameters 2
  for pattern in patterns do
    for (proof, body, parameters) in alternatives.reverse do
      let candidatePatterns := #[body] ++ if let some (_, lhs, rhs) := body.eq? then #[lhs, rhs] else #[]
      for candidate in candidatePatterns do
        let attempt ← SearchBudget.create 160
        let result ← attempt.run <| withoutModifyingState do
          unless ← AttributeLemmas.matchingHead candidate pattern do return none
          unless ← matchConclusion candidate pattern do return none
          -- A partial match can pick an unrelated term of the right type.
          -- Require the selected hypotheses to support that instance.
          let requireHypothesis := requireHypothesis || candidate != body
          discharge parameters 0 hypotheses proof false requireHypothesis (← IO.mkRef 96)
        if let some (some closed) := result then return some closed
  unless requireHypothesis do
    -- Hypotheses can fully determine parameters in a conclusion whose other
    -- side (such as a finite sum) does not yet appear in the goal.
    for (proof, _, parameters) in alternatives.reverse do
      let attempt ← SearchBudget.create 240
      let result ← attempt.run <| withoutModifyingState do
        let some closed ← discharge parameters 0 hypotheses proof false true (← IO.mkRef 96)
          | return none
        let type ← inferType closed
        for pattern in patterns do
          for conclusion in goalPatterns type do
            if (← AttributeLemmas.matchingHead conclusion pattern) &&
                (← withNewMCtxDepth <| isDefEq conclusion pattern) then
              return some closed
        return none
      if let some (some closed) := result then return some closed
  return none

/-- For an equality over an indexed carrier, inspect nearby imported modules.
The carrier's namespace and the required conclusion head make the candidate
list small without initializing Lean's full library-search index. -/
private def bridgeCandidates (hypotheses : Array (Expr × Expr)) (patterns : Array Expr) :
    MetaM (Array Name) := do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let mut carriers := #[]
  for (_, statement) in hypotheses do
    let some (type, _, _) := statement.eq? | continue
    unless type.isApp do continue
    let .const carrier _ := type.getAppFn | continue
    let some index := env.getModuleIdxFor? carrier | continue
    let module := modules[index]!
    let family := module.getPrefix
    unless carriers.any (·.1 == carrier) do
      carriers := carriers.push (carrier, if family.getPrefix.isAnonymous then module else family)
  let heads := patterns.filterMap (·.getAppFn.constName?)
  let mut result := #[]
  for (carrier, family) in carriers do
    for (name, index) in modules.zipIdx do
      unless family.isPrefixOf name do continue
      for info in env.header.moduleData[index]!.constants do
        unless info.isTheorem && carrier.isPrefixOf info.name do continue
        let mut body := info.type
        while body.isForall do body := body.bindingBody!
        let selects (result : Expr) := result.getAppFn.constName?.any heads.contains
        let mentionsCarrier (e : Expr) := (e.find? (·.isConstOf carrier)).isSome
        let relevant := match body.iff? with
          | some (lhs, rhs) => (selects rhs && mentionsCarrier lhs) || (selects lhs && mentionsCarrier rhs)
          | none => selects body && mentionsCarrier info.type
        if relevant then result := result.push info.name
        if result.size >= 48 then return result
  return result

/-- Add checked instances of supplied theorems and bridges from the imported
library. A discovered bridge must consume a selected hypothesis. -/
def collect (premises : Array Premise) (target : Expr) (exclude? : Option Name)
    (discover : Bool) : MetaM (Array Premise) := do
  if target.hasMVar then return #[]
  let budget ← SearchBudget.create 2400
  let patterns := (goalPatterns target).extract 0 12
  let hypotheses ← premises.filterMapM fun premise => do
    if premise.origin == .negatedGoal || !premise.levelParams.isEmpty then return none
    return some (premise.proof, ← inferType premise.proof)
  let hints := premises.filter fun premise => match premise.origin with
    | .hint _ => true
    | _ => false
  let views ← if discover then pure #[]
    else pure ((← budget.run (classSynonyms hints)).getD #[])
  let carriers ← if views.isEmpty then pure #[]
    else pure ((← budget.run (observedCarriers target)).getD #[])
  let add (result : Array Premise) (label : String) (proof : Expr)
      (patterns : Array Expr) (discovered : Bool) : MetaM (Array Premise) := do
    let proof?? ← budget.run <| withoutModifyingState do
      let normal ← specialize proof patterns hypotheses discovered
      if normal.isSome || carriers.isEmpty || discovered then return normal
      specializeSynonym proof target views carriers hypotheses
    let some (some proof) := proof?? | return result
    let statement ← Premise.normalize (← inferType proof)
    let reflexive := statement.eq?.any (fun (_, l, r) => l == r) ||
      statement.iff?.any (fun (l, r) => l == r)
    if reflexive || (premises ++ result).any (·.statement == statement) then return result
    if discovered then
      if let some exclude := exclude? then
        if (← getEnv).contains exclude then
          let safe ← budget.run <| SiblingLemmas.dependsOnTarget proof exclude (← IO.mkRef {})
          unless safe == some false do return result
    return result.push { proof, statement, origin := .specialized label discovered }
  let supplied := hints.filter (·.proof.getAppFn.isConst) ++
    hints.filter (!·.proof.getAppFn.isConst)
  let mut result := #[]
  for premise in supplied do
    if result.size >= 8 || (← budget.exhausted) then break
    let .hint label := premise.origin | continue
    unless (← inferType premise.proof).isForall do continue
    let added ← budget.run <| withoutModifyingState do
      let levels ← premise.levelParams.toList.mapM fun _ => mkFreshLevelMVar
      let proof := premise.proof.instantiateLevelParams premise.levelParams.toList levels
      add result label proof patterns false
    result := added.getD result
  if !discover || hypotheses.isEmpty then return result
  let some candidates ← budget.run (bridgeCandidates hypotheses patterns) | return result
  for name in candidates do
    if result.size >= 8 || (← budget.exhausted) then break
    if exclude? == some name then continue
    let added ← budget.run <| withoutModifyingState do
      add result name.toString (← mkConstWithFreshMVarLevels name) patterns true
    result := added.getD result
  return result

end VampireHammer.Export.BridgeLemmas
