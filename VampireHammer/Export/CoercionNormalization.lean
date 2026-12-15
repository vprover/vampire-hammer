import VampireHammer.Lemma
import VampireHammer.Export.SearchBudget
import VampireHammer.Export.ProjectionEvidence

/-! Coercions of bundled objects in a normal form, with their laws.

Bundled maps and subobjects reach the prover through coercions `⇑f x` and
`↑s`. The same value appears in many shapes (`⇑(g.comp f) x`, `g (f x)`,
`⇑f.toMonoidHom x`, …), and two bundled values with equal coercions are only
equal by extensionality. Lean's `simp` normal form settles both; this module
brings that normal form to the instantiated problem:

* every instantiated fact containing a coercion gets a copy whose coercion
  subterms are rewritten by the `@[simp]` set (Mathlib's `coe_comp`,
  `coe_mk`, `comp_apply`, …) and whose coercion instances are the canonical
  synthesized ones; other subterms are left alone, and the original fact is
  kept. With a constant codomain, monomorphization represents
  `@DFunLike.coe F α (fun _ => β) i` as one binary application symbol
  `F → α → β`; instances that are equal only by unfolding (`MonoidHom` maps
  coerced through `MonoidHomClass` or directly) would split it into several;
* every coercion `@DFunLike.coe F α (fun _ => β) _` or `@SetLike.coe A B _` of
  the problem gets its extensionality (`f = g ↔ ∀ x, f x = g x`) and the
  injectivity of the coercion;
* observed registered coercions and projections can obtain the same laws
  from a checked proof field of their receiver or from the sole data field
  of their carrier structure.

The existing Mathlib extensionality lemmas and fallback laws are found by
name and skipped when absent. Every new fact carries a checked proof. -/

register_option vampire.normalizeCoercions : Bool := {
  defValue := true
  descr := "Add copies of instantiated facts whose coercions are in simp normal form"
}

register_option vampire.coercionLaws : Bool := {
  defValue := true
  descr := "Add checked injectivity and pointwise extensionality laws for observed coercions and structure projections"
}

namespace VampireHammer.Export.CoercionNormalization

open Lean Meta

def labelPrefix : String := "coercion normal form "
def lawLabelPrefix : String := "coercion law "

private def maxCopies : Nat := 64
private def maxCoercions : Nat := 16

/-- Heads rewritten by the normalization: the coercions and the plumbing
that their simp lemmas produce (`⇑g ∘ ⇑f`). -/
private def rewrittenHeads : Array Name :=
  #[`DFunLike.coe, `SetLike.coe, ``Function.comp, ``id]

/-- Rewrite a coercion only of a constructed bundled value (`⇑(g.comp f)`,
`⇑(MulHom.single i)`, `⇑⟨f, h⟩`). A coercion of a variable is where class laws
such as `map_mul` apply; rewriting with them would turn those very laws,
which are facts of the problem, into tautologies. -/
private def isRewritten (e : Expr) : Bool :=
  match e.getAppFn with
  | .const name _ =>
    if name == `DFunLike.coe || name == `SetLike.coe then
      let bundled := e.getAppArgs[if name == `DFunLike.coe then 4 else 3]?
      bundled.any fun value => value.getAppFn.isConst
    else rewrittenHeads.contains name
  | _ => false

/-- `∀ xs, a = a`, `∀ xs, a ↔ a` or `∀ xs, True`. -/
private def isTautology (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => do
    if body.isTrue then return true
    if let some (_, lhs, rhs) := body.eq? then return lhs == rhs
    if let some (lhs, rhs) := body.iff? then return lhs == rhs
    return false

private def mentionsCoercion (e : Expr) : Bool :=
  (e.find? fun e => e.isConstOf `DFunLike.coe || e.isConstOf `SetLike.coe).isSome

/-- Replace the instance of each coercion by the synthesized one when they are
definitionally equal, so that each bundled type has one application symbol. -/
private def canonicalizeInstances (type : Expr) : MetaM Expr :=
  Meta.transform type (post := fun e => do
    let arity := if e.isAppOf `DFunLike.coe then 4 else if e.isAppOf `SetLike.coe then 3 else 0
    if arity == 0 || e.getAppNumArgs < arity then return .done e
    let arguments := e.getAppArgs
    let current := arguments[arity - 1]!
    try
      let some canonical ← synthInstance? (← inferType current) | return .done e
      if canonical == current then return .done e
      unless ← withTransparency .instances <| withNewMCtxDepth <| isDefEq canonical current do
        return .done e
      return .done (mkAppN e.getAppFn (arguments.set! (arity - 1) canonical))
    catch _ => return .done e)

/-- The fact with its coercion subterms in simp normal form, or `none`. -/
private def normalize (context : Simp.Context) (fact : Lemma) : MetaM (Option Lemma) := do
  let defaults := Simp.mkDefaultMethodsCore {}
  let methods := { defaults with
    pre := fun e => if isRewritten e then Simp.rewritePre (rflOnly := false) e else return .continue
    post := fun e => if isRewritten e then Simp.rewritePost (rflOnly := false) e else return .done { expr := e } }
  let saved ← saveState
  -- `try` does not catch the heartbeat limit.
  tryCatchRuntimeEx (do
    let (result, _) ← withMaxHeartbeats 8000 <| Simp.main fact.type context (methods := methods)
    let normal ← withMaxHeartbeats 8000 <| canonicalizeInstances result.expr
    if normal == fact.type || normal.hasMVar || (← isTautology normal) then
      saved.restore
      return none
    let proof ← match result.proof? with
      | some equality => mkEqMP equality fact.proof
      | none => pure fact.proof
    -- Canonical instances are definitionally equal to the replaced ones.
    let proof ← mkExpectedTypeHint proof normal
    return some ⟨⟨proof, normal, .leaf s!"{labelPrefix}of {fact.deriv}"⟩, #[]⟩)
    fun error => do
      if error.isInterrupt then throw error
      saved.restore
      return none

/-- Copies of the coercion-carrying facts in simp normal form. -/
def normalizeFacts (facts : Array Lemma) : MetaM (Array Lemma) := do
  let candidates := facts.filter fun fact => fact.params.isEmpty && mentionsCoercion fact.type
  if candidates.isEmpty then return #[]
  let context ← Simp.mkContext { maxSteps := 512 } #[← getSimpTheorems] (← getSimpCongrTheorems)
  let mut copies := #[]
  for fact in candidates do
    if copies.size >= maxCopies then break
    if let some copy ← normalize context fact then
      trace[vampire] "Coercion normal form: {copy.type}"
      copies := copies.push copy
  return copies

/-- The coercion of a bundled type: `@SetLike.coe A B i` for a set-like
`A`, `@DFunLike.coe F α (fun _ => β) i` for maps with a constant codomain;
`none` for other types or without Mathlib. -/
private def bundledCoercion? (type : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let type ← whnfR type
  unless type.getAppFn.isConst do return none
  try withNewMCtxDepth do
    let level ← getLevel type
    if env.contains `SetLike.coe then
      let u ← decLevel level
      let v ← mkFreshLevelMVar
      let element ← mkFreshExprMVar (mkSort (.succ v))
      if let some inst ← synthInstance? (mkApp2 (mkConst `SetLike [u, v]) type element) then
        let coercion ← instantiateMVars (mkApp3 (mkConst `SetLike.coe [u, ← instantiateLevelMVars v])
          type element inst)
        unless coercion.hasMVar do return some coercion
    if env.contains `DFunLike.coe then
      let (v, w) := (← mkFreshLevelMVar, ← mkFreshLevelMVar)
      let domain ← mkFreshExprMVar (mkSort v)
      let codomain ← mkFreshExprMVar (← mkArrow domain (mkSort w))
      let cls := mkApp3 (mkConst `DFunLike [level, v, w]) type domain codomain
      if let some inst ← synthInstance? cls then
        let codomain ← instantiateMVars codomain
        let .lam _ _ body _ := codomain | return none
        if body.hasLooseBVars then return none
        let coercion ← instantiateMVars (mkApp4 (mkConst `DFunLike.coe
          [level, ← instantiateLevelMVars v, ← instantiateLevelMVars w]) type
          (← instantiateMVars domain) codomain inst)
        unless coercion.hasMVar do return some coercion
    return none
  catch _ => return none

/-- Closed coercions applied in the facts, as the partial applications
`@DFunLike.coe F α (fun _ => β) i` (with a constant codomain) and
`@SetLike.coe A B i`. -/
private def coercions (facts : Array Lemma) : MetaM (Array Expr) := do
  let original ← getLCtx
  let found ← IO.mkRef (#[] : Array Expr)
  let add (coercion : Expr) : MetaM Unit :=
    found.modify fun found =>
      if found.contains coercion || found.size >= maxCoercions then found else found.push coercion
  -- Types already looked at for an equation between bundled values.
  let equated ← IO.mkRef (#[] : Array Expr)
  for fact in facts do
    let _ ← Meta.transform fact.type (pre := fun e => do
      -- An equation between bundled values that need not be coerced
      -- anywhere (`mker f = prod ⊥ ⊤`): its coercion, for extensionality.
      if e.isAppOfArity ``Eq 3 then
        let type := e.getAppArgs[0]!
        if !type.hasLooseBVars && !type.hasMVar &&
            !type.hasAnyFVar (fun id => !original.contains id) && !(← equated.get).contains type then
          equated.modify (·.push type)
          if let some coercion ← bundledCoercion? type then add coercion
      let arity := if e.isAppOf `DFunLike.coe then 4 else if e.isAppOf `SetLike.coe then 3 else 0
      if arity == 0 || e.getAppNumArgs < arity then return .continue e
      let coercion := mkAppN e.getAppFn (e.getAppArgs.extract 0 arity)
      if coercion.hasAnyFVar (fun id => !original.contains id) || coercion.hasMVar then
        return .continue e
      if arity == 4 then
        let .lam _ _ codomain _ := e.getAppArgs[2]! | return .continue e
        if codomain.hasLooseBVars then return .continue e
      add coercion
      return .continue e)
  found.get

/-- `∀ f g, f = g ↔ …` from an extensionality lemma `ext_iff {f g}`, and
`∀ f g, ⇑f = ⇑g → f = g` from `coe_injective`, for one coercion. -/
private def laws (coercion : Expr) (evidenceBudget : Export.SearchBudget) : MetaM (Array Lemma) := do
  let env ← getEnv
  let arguments := coercion.getAppArgs
  let (extName, injectiveName) := if coercion.isAppOf `DFunLike.coe then
    (`DFunLike.ext_iff, `DFunLike.coe_injective) else (`SetLike.ext_iff, `SetLike.coe_injective)
  let bundled := arguments[0]!
  withLocalDeclD `f bundled fun f => withLocalDeclD `g bundled fun g => do
    let mut found := #[]
    if env.contains extName then
      try
        let proof ← mkAppOptM extName ((arguments.map some) ++ #[some f, some g])
        let type ← inferType proof
        found := found.push ⟨⟨← mkLambdaFVars #[f, g] proof, ← mkForallFVars #[f, g] type,
          .leaf s!"{lawLabelPrefix}extensionality of {coercion}"⟩, #[]⟩
      catch _ => pure ()
    let evidence ← evidenceBudget.run (ProjectionEvidence.injectivity? coercion)
    if let some law := evidence.join then
      found := found.push { law with deriv := .leaf s!"{lawLabelPrefix}injectivity of {coercion}" }
    -- Retain the established law if the optional dictionary inspection
    -- cannot finish in its budget or cannot see the proof through the receiver.
    else if env.contains injectiveName then
      try
        let premise ← mkEq (mkApp coercion f) (mkApp coercion g)
        let statement ← mkArrow premise (← mkEq f g)
        let injective ← mkAppOptM injectiveName (arguments.map some)
        let proof ← withLocalDeclD `h premise fun h => do
          let proof := mkAppN injective #[f, g, h]
          check proof
          mkLambdaFVars #[h] proof
        found := found.push ⟨⟨← mkLambdaFVars #[f, g] (← mkExpectedTypeHint proof statement),
          ← mkForallFVars #[f, g] statement,
          .leaf s!"{lawLabelPrefix}injectivity of {coercion}"⟩, #[]⟩
      catch _ => pure ()
    return found

private theorem pointwiseOfInjective {A : Sort u} {ι : Sort v} {B : ι → Sort w}
    (f : A → (i : ι) → B i) (injective : Function.Injective f) (x y : A) :
    x = y ↔ ∀ i, f x i = f y i :=
  ⟨fun h i => congrArg (fun z => f z i) h, fun h => injective (funext h)⟩

/-- The equality law for an observed map that is definitionally the sole data
field of a structure. Lean's constructor equality discards its proof fields. -/
private def projectionInjectivity? (function : Expr) : MetaM (Option Lemma) := withNewMCtxDepth do
  let .forallE _ domain result _ ← whnfR (← inferType function) | return none
  if result.hasLooseBVars then return none
  let type ← whnfR domain
  let .const name levels := type.getAppFn | return none
  let env ← getEnv
  unless !Lean.isClass env name && (getStructureInfo? env name).isSome do return none
  let some ctor := getNonRecStructureCtor? env name | return none
  let equalityName := mkInjectiveEqTheoremNameFor ctor.name
  withLocalDeclD `x domain fun x => withLocalDeclD `y domain fun y => do
    let fields (value : Expr) := (Array.range ctor.numFields).map (fun i => mkProj name i value)
    let left := fields x
    let right := fields y
    let data ← left.filterM fun field => return !(← isProof field)
    let #[field] := data | return none
    unless ← isDefEq field (mkApp function x) do return none
    let parameters := type.getAppArgs.extract 0 ctor.numParams
    let constructorEquality := mkAppN (mkConst equalityName levels) (parameters ++ left ++ right)
    let premise ← mkEq (mkApp function x) (mkApp function y)
    let conclusion ← mkEq x y
    let proof ← withLocalDeclD `h premise fun h => do
      let evidence ← mkEqMPR constructorEquality h
      let evidence ← mkExpectedTypeHint evidence conclusion
      mkLambdaFVars #[x, y, h] evidence
    Meta.check proof
    let statement ← mkForallFVars #[x, y] (← mkArrow premise conclusion)
    return some ⟨⟨proof, statement,
      .leaf s!"{lawLabelPrefix}projection injectivity of {function}"⟩, #[]⟩

/-- Recover pointwise extensionality from checked dictionary evidence when its
observed result is a function. Scalar-valued projections need only injectivity. -/
private def pointwiseLaw? (function : Expr) (injective : Lemma) : MetaM (Option Lemma) := do
  let .forallE _ domain result _ ← whnfR (← inferType function) | return none
  if result.hasLooseBVars then return none
  let .forallE .. ← whnfR result | return none
  withLocalDeclD `x domain fun x => withLocalDeclD `y domain fun y => do
    let evidence ← mkAppM ``pointwiseOfInjective #[function, injective.proof, x, y]
    let statement ← mkForallFVars #[x, y] (← inferType evidence)
    let proof ← mkLambdaFVars #[x, y] evidence
    Meta.check proof
    return some ⟨⟨proof, statement,
      .leaf s!"{lawLabelPrefix}pointwise extensionality of {function}"⟩, #[]⟩

/-- Coercion metadata gives the input position for registered functions.
For raw projections the receiver is itself the input, or supplies proofs for
an immediately following input. -/
private def observedArities (env : Environment) (coercions : NameMap CoeFnInfo) (name : Name) : Array Nat :=
  if let some info := coercions.find? name then
    match info.type with
    | .coeSort => #[]
    | _ => if info.numArgs == info.coercee + 1 then #[info.coercee] else #[]
  else if name == ``CoeFun.coe || name == ``CoeTC.coe then #[3]
  else match env.getProjectionFnInfo? name with
    | some info =>
      let receiverHasOtherFields : Bool := match env.find? info.ctorName with
        | some (.ctorInfo ctor) => ctor.numFields > 1
        | _ => false
      if info.fromClass then
        if receiverHasOtherFields then #[info.numParams + 1] else #[]
      else if receiverHasOtherFields then #[info.numParams, info.numParams + 1]
      else #[info.numParams]
    | none => #[]

/-- Collect partial applications of observed coercions and direct projections.
The observed spelling remains in the laws so it can meet the original facts. -/
private def observedProjectionLaws (facts : Array Lemma) (handled : Array Expr) : MetaM (Array Lemma) := do
  let budget ← Export.SearchBudget.create 768
  let laws ← IO.mkRef (#[] : Array Lemma)
  discard <| budget.run do
    let env ← getEnv
    let coercions := coeExt.getState env
    let lctx ← getLCtx
    let seen ← IO.mkRef ({} : Std.HashSet Expr)
    let finished : MetaM Bool := do
      return (← seen.get).size >= 24 || (← laws.get).size >= 8
    for fact in facts do
      if ← finished then break
      unless fact.params.isEmpty do continue
      let _ ← Meta.transform fact.type (pre := fun e => do
        if ← finished then return .done e
        unless e.isApp do return .continue e
        let .const name _ := e.getAppFn | return .continue e
        for arity in observedArities env coercions name do
          if ← finished then break
          if e.getAppNumArgs <= arity then continue
          let function := mkAppN e.getAppFn (e.getAppArgs.extract 0 arity)
          if function.hasMVar || function.hasAnyFVar (fun id => !lctx.contains id) ||
              handled.contains function || (← seen.get).contains function then continue
          seen.modify (·.insert function)
          let injective ← try
            match ← ProjectionEvidence.injectivity? function with
            | some evidence => pure (some evidence)
            | none => projectionInjectivity? function
          catch error =>
            if error.isInterrupt || error.isRuntime then throw error
            pure none
          let some injective := injective | continue
          let extensional ← try pointwiseLaw? function injective catch error =>
            if error.isInterrupt || error.isRuntime then throw error
            pure none
          for law in #[injective] ++ extensional.toArray do
            let law ← law.instantiateMVars
            if law.type.hasMVar || law.proof.hasMVar then continue
            trace[vampire] "Coercion law: {law.type}"
            laws.modify (·.push law)
        return .continue e)
  laws.get

/-- Extensionality and coercion injectivity for the coercions of the facts. -/
def coercionLaws (facts : Array Lemma) : MetaM (Array Lemma) := do
  let mut found := #[]
  let handled ← coercions facts
  let evidenceBudget ← Export.SearchBudget.create 768
  for coercion in handled do
    for law in ← laws coercion evidenceBudget do
      trace[vampire] "Coercion law: {law.type}"
      found := found.push law
  return found ++ (← observedProjectionLaws facts handled)

/-- The extension passed to `Auto.Monomorphization.monomorphize`. -/
def extend (facts : Array Lemma) : MetaM (Array Lemma) := do
  let options ← getOptions
  let normalized ← if vampire.normalizeCoercions.get options then normalizeFacts facts else pure #[]
  let laws ← if vampire.coercionLaws.get options then coercionLaws facts else pure #[]
  return normalized ++ laws

end VampireHammer.Export.CoercionNormalization
