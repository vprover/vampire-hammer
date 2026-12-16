import VampireHammer.Lemma
import VampireHammer.FactReporting
import VampireHammer.Replay.Diagnostics
import VampireHammer.SourceNormalization
import VampireHammer.UnfoldingPlan
import VampireHammer.AttributeLemmas
import VampireHammer.Options
import VampireHammer.Export.ConstructorFacts
import VampireHammer.Export.InstanceDefinitions
import VampireHammer.Export.ProjectionDefinitions
import VampireHammer.Export.CoercionBridges
import VampireHammer.Export.LawInstances
import VampireHammer.Export.SiblingLemmas
import VampireHammer.Export.SuggestedLemmas
import VampireHammer.Export.TacticOracles
import VampireHammer.Export.DataWitnesses
import VampireHammer.Export.SearchBudget

/-!
Collect requested facts, local structure laws and attribute lemmas, and perform checked source
normalization before reification.
-/

register_option vampire.projectLocalInstances : Bool := {
  defValue := false
  descr := "In vampire only [*], let the wide export project proof fields of local instance binders. Does not search for library lemmas"
}

register_option vampire.projectLocalStructures : Bool := {
  defValue := false
  descr := "In vampire only [*], let the wide export project proof fields of local record arguments. Does not search for library lemmas"
}

namespace VampireHammer.Export.Internal

open Lean Meta Elab Tactic


/-- Match the dependent binder types of projected laws against local family
types so that the resulting instances can pass the quasi-monomorphic gate.
Off by default because additional laws increase monomorphization work. The
earlier category-only experiment produced no recoveries on a 200-theorem
sample. -/
register_option vampire.objectLaws : Bool := {
  defValue := false
  descr := "Specialize projected local laws by matching their dependent binders against local family types (experimental)"
}

/-- Label prefix of the facts projected from local typeclass instances. -/
def typeclassLawLabel : String := "typeclass law "

/-- Label prefix for optional laws stored in ordinary local records. -/
def structureLawLabel : String := "structure law "

/-- The required negated goal, preserved through checked source transformations. -/
def negatedGoalLabel : String := "vampire required negated goal"

/-- Maximum number of instantiations per projected law. -/
private def maxLawInstantiations : Nat := 3

/-- Maximum number of laws instantiated per collection. -/
private def maxObjectLawFacts : Nat := 12

/-- Key an applied family by its head. Universes and fixed arguments are
checked when matching the whole dependent binder type. -/
private def lawFamily? (type : Expr) : MetaM (Option HeadIndex) := do
  let type ← whnfR type
  unless type.isApp do return none
  match type.getAppFn with
  | .const name _ => return some (.const name)
  | .fvar id => return some (.fvar id)
  | .proj name idx _ => return some (.proj name idx)
  | _ => return none

/-- Index only the local declaration types present before opening any law.
The law's own bound data must never provide evidence for specialization. -/
private def localLawTypes : MetaM (Std.HashMap HeadIndex (Array Expr)) := do
  let mut types : Std.HashMap HeadIndex (Array Expr) := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if type.hasMVar then continue
    let some family ← lawFamily? type | continue
    let known := types[family]?.getD #[]
    unless known.contains type do types := types.insert family (known.push type)
  return types

/-- Whether some binder of `type` has a type mentioning an earlier binder:
the quasi-monomorphic gate of monomorphization rejects such facts. -/
private def binderDependsOnEarlier (type : Expr) : MetaM Bool := do
  forallTelescope type fun binders _ => do
    let mut ids : Array FVarId := #[]
    for binder in binders do
      let binderType ← instantiateMVars (← inferType binder)
      if binderType.hasAnyFVar ids.contains then return true
      ids := ids.push binder.fvarId!
    return false

/-- The leading binders of a law that later binders' types depend on, if they
form the whole leading prefix and no later binder depends on another later
one. Projected structure laws quantify over objects and then over morphisms
between them (`∀ X Y Z, (f : X ⟶ Y) (g : Y ⟶ Z), …`); the object prefix is
what the quasi-monomorphic gate rejects, so it is what has to be
instantiated. -/
private def objectPrefix? (binders : Array Expr) : MetaM (Option (Array Expr)) := do
  let mut objectPrefix : Array Expr := #[]
  let mut i := 0
  while i < binders.size do
    let binder := binders[i]!
    let mentioned ← binders[i + 1:].anyM fun later => do
      let type ← instantiateMVars (← inferType later)
      return type.hasAnyFVar (· == binder.fvarId!)
    unless mentioned do break
    objectPrefix := objectPrefix.push binder
    i := i + 1
  if objectPrefix.isEmpty then return none
  for later in binders[i:] do
    let type ← instantiateMVars (← inferType later)
    if type.hasAnyFVar fun id =>
        (binders.any fun b => b.fvarId! == id) &&
          !(objectPrefix.any fun b => b.fvarId! == id) then
      return none
  return some objectPrefix

/-- Instantiate the object prefix of a projected law where every dependent
data binder matches a local type. Matching whole types in one metavariable
context preserves shared indices, including repeated uses within a binder. -/
private def instantiateLawObjects (proof type : Expr) (label : String)
    (localTypes : Std.HashMap HeadIndex (Array Expr)) (limit : Nat) :
    MetaM (Array Lemma) := do
  let some (objects, patterns) ← forallTelescope type fun binders _ => do
    let some objects ← objectPrefix? binders | return none
    let ids := objects.map Expr.fvarId!
    let patterns ← binders[objects.size:].toArray.filterMapM fun binder => do
      let binderType ← instantiateMVars (← inferType binder)
      return if binderType.hasAnyFVar ids.contains then some binderType else none
    return some (objects, patterns)
    | return #[]
  let (metas, _, _) ← forallMetaBoundedTelescope type objects.size
  let mut constraints := #[]
  for pattern in patterns do
    let pattern := pattern.replaceFVars objects metas
    let some family ← lawFamily? pattern | return #[]
    let some candidates := localTypes[family]? | return #[]
    constraints := constraints.push (pattern, candidates)
  constraints := constraints.insertionSort fun left right => left.2.size < right.2.size
  let context ← getLCtx
  let attempts ← IO.mkRef (128 : Nat)
  let rec search (remaining : List (Expr × Array Expr)) (found : Array (Array Expr)) :
      MetaM (Array (Array Expr)) := do
    if found.size >= limit then return found
    let (pattern, candidates) :: rest := remaining | do
      let values ← metas.mapM instantiateMVars
      if values.any (fun value => value.hasMVar || value.hasLooseBVars ||
          (collectFVars {} value).fvarIds.any (!context.contains ·)) || found.contains values then
        return found
      return found.push values
    let mut found := found
    for candidate in candidates do
      if found.size >= limit || (← attempts.get) == 0 then break
      attempts.modify (· - 1)
      let saved ← saveState
      if ← isDefEq pattern candidate then
        found ← search rest found
      saved.restore
    return found
  let assignments ← search constraints.toList #[]
  assignments.filterMapM fun values => do
    let instantiated ← instantiateMVars (mkAppN proof values)
    let type ← instantiateMVars (← inferType instantiated)
    if instantiated.hasMVar || type.hasMVar then return none
    Meta.check instantiated
    return some ⟨⟨← mkExpectedTypeHint instantiated type, type, .leaf label⟩, #[]⟩

/-- Unrestricted enrichment and the two independent wildcard opt-ins. -/
private inductive LawScope where
  | ordinary
  | instances
  | records
  deriving BEq

/-- Project proposition fields from the actual local structure value, including
inherited fields. This handles both class instances and ordinary records such
as functors. Data fields are ignored; no global instance search or mathematical
lemma names are needed. -/
private def collectLocalStructureLaws (exclude? : Option Name) (scope : LawScope := .ordinary) :
    MetaM (Array Lemma) := do
  let env ← getEnv
  let mut laws := #[]
  let mut instantiatedLaws := 0
  let mut localTypes : Option (Std.HashMap HeadIndex (Array Expr)) := none
  let restricted := scope != .ordinary
  let allowance ← if !restricted && vampire.objectLaws.get (← getOptions) then
    some <$> Export.SearchAllowance.create 1024 else pure none
  for fVarId in (← getLCtx).getFVarIds do
    let decl ← fVarId.getDecl
    if decl.isAuxDecl then continue
    if restricted && decl.isImplementationDetail then continue
    if scope == .instances && decl.binderInfo != .instImplicit then continue
    if scope == .records && (decl.isLet || decl.binderInfo == .instImplicit) then continue
    let structureType ← instantiateMVars decl.type
    if scope == .records then
      if ← isProp structureType then continue
    let className? ← Meta.isClass? structureType
    if scope == .instances && className?.isNone then continue
    let structureName ← match className? with
      | some name => pure name
      | none =>
        -- Local proof hypotheses already belong to the requested fact set.
        -- Projecting their logical fields would also bypass explicit hints.
        if ← isProp structureType then continue
        let .const name _ := (← whnf structureType).getAppFn | continue
        pure name
    -- Nonempty and other inductives do not have structure projection metadata.
    if (Lean.getStructureInfo? env structureName).isNone then continue
    let label := if className?.isSome then typeclassLawLabel else structureLawLabel
    trace[vampire] "Extracting proposition-valued fields from local {structureName} value {decl.userName}"
    for fieldName in Lean.getStructureFieldsFlattened env structureName true do
      if restricted && laws.size >= 32 then return laws
      let saved ← saveState
      try
        let proof ← Meta.mkProjection (mkFVar fVarId) fieldName
        -- When reproving a generated projection theorem, access the instance
        -- field with the kernel's primitive projection instead of referring
        -- to that same theorem as a premise.
        let proof := Id.run do
          let .const name _ := proof.getAppFn | return proof
          unless exclude? == some name do return proof
          let some info := env.getProjectionFnInfo? name | return proof
          let some projectedStructure := env.getProjectionStructureName? name | return proof
          let args := proof.getAppArgs
          if info.numParams >= args.size then return proof
          return mkAppN (.proj projectedStructure info.i args[info.numParams]!)
            (args.extract (info.numParams + 1) args.size)
        let type ← instantiateMVars (← inferType proof)
        if ← Meta.isProp type then
          if restricted then
            if proof.hasMVar || type.hasMVar then continue
            Meta.check proof
          -- A record can carry a relation as a named property. For example
          -- a lower adjoint's Galois connection unfolds to a quantified
          -- equivalence. Retain the original term as evidence of that law.
          let type ← if scope == .records && !type.isForall then do
              let expanded ← withTransparency .default <| whnf type
              pure (if expanded.isForall then expanded else type)
            else pure type
          let fieldLabel := s!"{label}{fieldName} from {decl.userName} : {structureName}"
          -- The raw law is always kept: even when the export gate drops it,
          -- its quantified form still drives the constant-instance
          -- specialization of other facts (premises such as `Category.assoc`)
          -- during monomorphization.
          laws := laws.push ⟨⟨proof, type, .leaf fieldLabel⟩, #[]⟩
          if let some allowance := allowance then
            if instantiatedLaws < maxObjectLawFacts && (← binderDependsOnEarlier type) then
              if localTypes.isNone then
                localTypes := some ((← allowance.run localLawTypes).getD {})
              let specializedLabel := s!"{label}{fieldName} at objects from {decl.userName} : {structureName}"
              let limit := min maxLawInstantiations (maxObjectLawFacts - instantiatedLaws)
              let instantiated := (← allowance.run
                (instantiateLawObjects proof type specializedLabel (localTypes.getD {}) limit)).getD #[]
              laws := laws ++ instantiated
              instantiatedLaws := instantiatedLaws + instantiated.size
      catch _ =>
        saved.restore
        trace[vampire] "Could not inspect field {fieldName} of local structure {structureName}"
  trace[vampire] "Collected {laws.size} proposition-valued local structure laws"
  pure laws

/-- Lower variable-indexed numeral notation to the ordinary `Nat.cast`
operation when Lean can justify that reduction by definitional equality.

lean-auto gives numeric literals special Lam syntax.  Its reifier deliberately
expects the index of `OfNat.ofNat` to be a literal, so a term such as
`OfNat.ofNat n : R` (where `n : Nat` is a variable) stops reification before
it can be treated as an ordinary first-order operation.  For the usual
algebraic instances, however, that notation is definitionally the canonical
map `Nat.cast : Nat → R`.  Once exposed, `Nat.cast` is a perfectly ordinary
opaque first-order function of type `Nat → R`.

This is a *definitional* source normalization, not a rewrite by a theorem and
not a simplifier pass.  We build the `Nat.cast` candidate using the available
`NatCast R` instance and keep it only if Lean's kernel says it is definitionally
equal to the original `OfNat` expression.  Consequently custom `OfNat R n`
instances that are not induced by a `NatCast R` are left untouched; their
meaning cannot in general be represented by one uniform `Nat → R` function.
-/
private def lowerDefeqNatCasts (type : Expr) : MetaM Expr :=
  -- `Meta.transform` opens binders before invoking `post`, so `inferType` and
  -- instance search below also work for numeral notation under quantifiers.
  Meta.transform type (post := fun expression => do
    let function := expression.getAppFn
    let arguments := expression.getAppArgs
    unless function.isConstOf ``OfNat.ofNat && arguments.size == 3 do
      return .done expression
    -- Auto already recognizes literal indices. Replacing them can introduce
    -- Nat.cast instances after its constant-instance catalogue was collected.
    if let .lit (.natVal _) := arguments[1]! then return .done expression
    try
      let resultType ← inferType expression
      -- `resultType : Type level`, so the universe argument of `Nat.cast` is
      -- `level` (not the successor level of the type of `resultType`).  Its
      -- instance argument is built explicitly, rather than with `mkAppM`, so
      -- instance synthesis already knows the target type `resultType`.
      let .sort (.succ level) ← inferType resultType
        | return .done expression
      let natCastType ← mkAppM ``NatCast #[resultType]
      let natCastInstance ← synthInstance natCastType
      let cast := mkApp3 (mkConst ``Nat.cast [level]) resultType natCastInstance arguments[1]!
      if ← isDefEq expression cast then
        trace[vampire] "Lowered variable-indexed OfNat notation to Nat.cast"
        return .done cast
      else
        return .done expression
    catch _ =>
      -- Most `OfNat` instances do not provide a uniform `NatCast`.  They must
      -- not be guessed at: retaining the original term lets the normal
      -- lean-auto diagnostics explain that the source is outside this TF0
      -- lowering fragment.
      return .done expression)

/-- Apply the definitionally checked numeral lowering to the proposition type
of one source fact.  The proof object itself is retained: Lean accepts it at
the new type because the transformation above only uses definitional equality.
-/
private def lowerDefeqNatCastsInLemma (lemma : Lemma) : MetaM Lemma := do
  let ⟨fact, parameters⟩ := lemma
  let type ← lowerDefeqNatCasts fact.type
  pure ⟨{ fact with type }, parameters⟩

/-- Each kind of local projection gets one shared budget. These searches
never synthesize additional classes or collect library theorems. -/
private def selectedLaws (exclude? : Option Name) (scope : LawScope) :
    MetaM (Array Lemma) := do
  let budget ← Export.SearchBudget.create 1200
  let result ← budget.run <| withoutModifyingState <| withNewMCtxDepth do
    let laws ← collectLocalStructureLaws exclude? scope
    laws.mapM fun law => do SourceNormalization.normalizeLemma (← lowerDefeqNatCastsInLemma law)
  return result.getD #[]

/-- Export the proofs carried by local instance binders. -/
def selectedInstanceLaws (exclude? : Option Name) : MetaM (Array Lemma) :=
  selectedLaws exclude? .instances

/-- Export the proofs carried by ordinary record arguments. -/
def selectedRecordLaws (exclude? : Option Name) : MetaM (Array Lemma) :=
  selectedLaws exclude? .records

/-- The facts of a base collection that `enrichFacts` builds on. -/
structure BaseFacts where
  /-- The requested propositions, the negated goal (labelled
  `negatedGoalLabel`) included. Explicit hints are labelled `❰term❱`. -/
  lemmas : Array Lemma
  /-- Inhabitation facts `∀ xs, α`. -/
  inhabitants : Array Lemma
  /-- The inhabitation facts stated by explicit hints (also in `inhabitants`).
  `vampire only` keeps the inhabitants that mention only their variables. -/
  hintInhabitants : Array Lemma := #[]
  /-- Closed non-proposition hints with their labels, for coercion bridges. -/
  hintValues : Array (Expr × String × Array Name) := #[]
  /-- Every non-proposition hint, for `DataWitnesses`. -/
  witnesses : Array DataWitnesses.Witness := #[]

/-- The facts `enrichFacts` adds that do not depend on the instance mode: all
but the attribute lemmas (`AttributeLemmas.collect`), each normalized. The
routes of one goal (wide and equations) share them. -/
structure EnrichParts where
  requested : Array Lemma
  structureLaws : Array Lemma
  extLemmas : Array Lemma
  oracleFacts : Array Lemma
  siblingLemmas : Array Lemma
  suggestedLemmas : Array Lemma
  witnessFacts : Array Lemma
  instanceDefinitions : Array Lemma
  projectionDefinitions : Array Lemma
  coercionBridges : Array Lemma
  constructorLaws : Array Lemma
  lawInstances : Array Lemma

/-- Whether the parts mention no metavariable, so that they stay valid when a
route's state is rolled back. -/
def EnrichParts.closed (parts : EnrichParts) : Bool :=
  let all := parts.requested ++ parts.structureLaws ++ parts.extLemmas ++ parts.oracleFacts ++
    parts.siblingLemmas ++ parts.suggestedLemmas ++ parts.witnessFacts ++
    parts.instanceDefinitions ++ parts.projectionDefinitions ++ parts.coercionBridges ++
    parts.constructorLaws ++ parts.lawInstances
  all.all fun lemma => !lemma.proof.hasMVar && !lemma.type.hasMVar

/-- Supplement a base collection with the facts the problem needs beyond the
requested ones: laws contained in local structure values (including the
theorem's typeclass parameters), attribute, sibling and suggested lemmas, data
witnesses, instance and projection definitions, constructor facts, law
instances, coercion bridges, `Bool` and `decide` facts, and definition
alignment. `constructorProjections` adds the projection laws of structure
constructors. -/
def enrichFacts (base : BaseFacts) (negHyp : FVarId) (exposedDefinitions : Array Name := #[])
    (constructorProjections : Bool := false) (focused : Bool := false)
    (parts? : Option (IO.Ref (Option EnrichParts)) := none) :
    TacticM (Array Lemma × Array Lemma) := do
  let nestedDefinitions ← liftMetaM <|
    SourceNormalization.collectLogicalDefinitions (← negHyp.getType)
  let hintInhabitants := base.hintInhabitants
  let hintValues := base.hintValues
  let witnesses := base.witnesses
  let inhs := base.inhabitants
  let lemmas ← liftMetaM <| base.lemmas.mapM lowerDefeqNatCastsInLemma
  let onlyFacts := vampire.onlyFacts.get (← getOptions)
  if focused || onlyFacts then
    -- The focused and only modes use the base facts without projecting
    -- instance laws or adding datatype and Bool facts here.
    let selected := (lemmas ++ hintInhabitants).foldl (fun ids lemma =>
      collectFVars ids lemma.proof) {}
    let inhs ← inhs.filterM fun fact => do
      for id in (collectFVars {} fact.proof).fvarIds do
        if (← isProp (← id.getType)) && !selected.fvarSet.contains id then return false
      return true
    let lemmas ← liftMetaM <| lemmas.mapM SourceNormalization.normalizeLemma
    -- The unfolding plan adds no facts, so it applies here as well: a
    -- hypothesis `Monotone f` kept folded would be an atom that no other
    -- fact of the problem can meet. Not with `only`: the user's facts are
    -- taken as they are written.
    if !onlyFacts && SourceNormalization.unfoldMode (← getOptions) == .plan then
      let requested := exposedDefinitions ++ nestedDefinitions.filter (!exposedDefinitions.contains ·)
      let lemmas ← liftMetaM do
        let facts := lemmas.map fun lemma => (lemma.type, UnfoldingPlan.side lemma.deriv)
        UnfoldingPlan.applyToLemmas (← UnfoldingPlan.plan facts requested) lemmas
      return (lemmas, inhs)
    return (lemmas, inhs)
  -- Bridges match the functions as the user wrote them; normalization can
  -- expand `∏ i ∈ s, f i` into `Multiset`/`Quot` internals.
  let sourceLemmas := lemmas
  let requestedProofs := lemmas.map (·.proof)
  -- Relevance comes from the requested source problem. Exploring every
  -- universally quantified class law would pull in unrelated attributed facts.
  -- The attribute lemmas depend on the instance mode (`AttributeLemmas.collect`);
  -- everything else here is shared by the routes of one goal (`parts?`).
  let start ← IO.monoMsNow
  let attributeLemmas ← liftMetaM <| AttributeLemmas.collect lemmas (← Term.getDeclName?)
  let afterAttribute ← IO.monoMsNow
  let declName? ← Term.getDeclName?
  let cached ← match parts? with
    | some ref => ref.get
    | none => pure none
  let parts ← match cached with
    | some parts => pure parts
    | none => do
      -- `@[ext]` theorems at the problem's equations, and facts proved by tactic
      -- oracles (`positivity`, `norm_num`) about its terms.
      let extLemmas ← liftMetaM <| AttributeLemmas.extLemmas lemmas
      let afterExt ← IO.monoMsNow
      let oracleFacts ← TacticOracles.collect lemmas
      let afterOracles ← IO.monoMsNow
      VampireHammer.timingLog s!"ENRICH attr={attributeLemmas.size}/{afterAttribute - start}ms ext={extLemmas.size}/{afterExt - afterAttribute}ms oracle={oracleFacts.size}/{afterOracles - afterExt}ms"
      trace[vampire.timing] "attribute lemmas: {attributeLemmas.size} in {afterAttribute - start} ms, \
        ext lemmas: {extLemmas.size} in {afterExt - afterAttribute} ms, \
        oracle facts: {oracleFacts.size} in {afterOracles - afterExt} ms"
      -- Siblings anchor on the same requested facts; their selection is disabled by
      -- default and measured independently of the attribute lemmas.
      let siblingLemmas ← liftMetaM <| SiblingLemmas.collect lemmas declName?
      -- Library suggestions rank environment theorems by the symbols of the goal
      -- and local hypotheses; disabled by default.
      let suggestedLemmas ← liftMetaM do
        let .app (.const ``Not _) target ← instantiateMVars (← negHyp.getType) | pure #[]
        SuggestedLemmas.collect lemmas target declName?
      -- Data arguments that monomorphization cannot choose, such as the
      -- equivalence of `Equiv.isEmpty`, from non-proposition hints and local data.
      let witnessFacts ← liftMetaM do
        let premises := lemmas.filter fun lemma => match lemma.deriv with
          | .leaf label => label.startsWith "❰"
          | _ => false
        let propositions ← (← getLCtx).getFVars.filterMapM fun x => do
          let type ← instantiateMVars (← inferType x)
          return if ← isProp type then some type else none
        DataWitnesses.instantiate premises witnesses propositions
      let structureLaws ← liftMetaM <|
        (← collectLocalStructureLaws declName?).mapM lowerDefeqNatCastsInLemma
      let normalize (lemmas : Array Lemma) : TacticM (Array Lemma) :=
        liftMetaM <| lemmas.mapM SourceNormalization.normalizeLemma
      let requestedLemmas ← normalize lemmas
      let structureLaws ← normalize structureLaws
      let witnessFacts ← normalize witnessFacts
      -- Premises instantiated at witnesses count as requested: their bundled
      -- values need the same projection and constructor equations.
      let requested := requestedLemmas ++ witnessFacts
      -- Logically defined local operations keep their symbol; the definition is
      -- an extra fact. Its constructors (`Low`, `High`) also need their laws.
      let instanceDefinitions ← normalize (← liftMetaM <| InstanceDefinitions.collect requested)
      -- `(e.symm).toFun y` and `e.invFun y` are one term for Lean but two symbols
      -- for the prover; the defining equation of the projection relates them.
      let projectionDefinitions ← normalize (← liftMetaM <| ProjectionDefinitions.collect requested)
      let constructorLaws ← liftMetaM <| ConstructorFacts.collect (requested ++ instanceDefinitions)
        (projections := constructorProjections)
      -- Law-instance facts pass through the same checked normalization as the
      -- structure laws: both are projected theorems rather than source hypotheses.
      -- Besides the requested facts, the fields of the caller's own local
      -- instances anchor the search: an operation such as `Nat` addition can occur
      -- inside an instance field (`natCast_succ`) without occurring in any
      -- hypothesis or goal.  Anchoring on those fields keeps every operation of
      -- the problem context covered by its `Std` laws without a built-in theory.
      let anchoredFacts := requestedLemmas ++ structureLaws
      -- The structure laws remain in the problem as axioms, so a law they already
      -- states (the `one_mul` and `mul_one` fields of a local `MulOneClass`, say)
      -- needs no synthesized copy.  The requested facts are deliberately not in
      -- that baseline: the goal is negated rather than kept, so even a law it
      -- states must still be exported as an axiom.
      let statedLaws := structureLaws.map (·.type)
      let lawInstances ← normalize (← liftMetaM <| LawInstances.collect anchoredFacts statedLaws)
      -- Generic laws such as `map_prod (f : F)` need a coercion `⇑f` of the
      -- problem; relate bundled maps to the plain functions of the goal.
      let coercionBridges ← normalize (← liftMetaM do
        return (← CoercionBridges.hintBridges hintValues sourceLemmas) ++
          (← CoercionBridges.collect sourceLemmas))
      let parts : EnrichParts := {
        requested := requestedLemmas, structureLaws, witnessFacts
        extLemmas := ← normalize extLemmas, oracleFacts := ← normalize oracleFacts
        siblingLemmas := ← normalize siblingLemmas, suggestedLemmas := ← normalize suggestedLemmas
        instanceDefinitions, projectionDefinitions, coercionBridges, constructorLaws, lawInstances }
      if let some ref := parts? then
        if parts.closed then ref.set (some parts)
      pure parts
  if cached.isSome then
    trace[vampire.timing] "attribute lemmas: {attributeLemmas.size} in {afterAttribute - start} ms \
      (the other enrichment shared with an earlier route)"
  let attributeLemmas ← liftMetaM <| attributeLemmas.mapM SourceNormalization.normalizeLemma
  let lemmas := parts.requested ++ parts.structureLaws ++ attributeLemmas ++ parts.extLemmas ++
    parts.oracleFacts ++ parts.siblingLemmas ++ parts.suggestedLemmas ++ parts.witnessFacts ++
    parts.instanceDefinitions ++ parts.projectionDefinitions ++ parts.coercionBridges ++
    parts.constructorLaws ++ parts.lawInstances
  -- `Bool` is an uninterpreted sort for the prover; the former lean-auto `boolFacts`
  -- state its constants but not that they are its only values.
  let mentionsBool := lemmas.any fun lemma => (lemma.type.find? (·.isConstOf ``Bool)).isSome
  let exhaustive := mkConst ``Bool.eq_false_or_eq_true
  let exhaustiveType ← liftMetaM <| inferType exhaustive
  let lemmas := if mentionsBool then
      lemmas.push ⟨⟨exhaustive, exhaustiveType, .leaf "Bool.eq_false_or_eq_true"⟩, #[]⟩
    else lemmas
  -- `decide p` that is not rewritten to a proposition is otherwise an
  -- unrelated Boolean function of `p`.
  let mentionsDecide := lemmas.any fun lemma =>
    (lemma.type.find? (·.isConstOf ``Decidable.decide)).isSome
  let decideSpec := mkConst ``decide_eq_true_eq
  let decideSpecType ← liftMetaM <| inferType decideSpec
  let lemmas := if mentionsDecide then
      lemmas.push ⟨⟨decideSpec, decideSpecType, .leaf "decide_eq_true_eq"⟩, #[]⟩
    else lemmas
  let lemmas := lemmas.map fun lemma =>
    if requestedProofs.contains lemma.proof then lemma else FactReporting.markLemma lemma
  -- `grind` mode: the facts stay folded above the reducible boundary, which
  -- `normalizeLemma` already opened; equation lemmas relate the rest.
  if ← SourceNormalization.grindMode then return (lemmas, inhs)
  if vampire.unfoldingPlan.get (← getOptions) then
    -- One decision per definition for the whole problem; see `UnfoldingPlan`.
    let requested := exposedDefinitions ++ nestedDefinitions.filter (!exposedDefinitions.contains ·)
    let lemmas ← liftMetaM do
      let facts := lemmas.map fun lemma => (lemma.type, UnfoldingPlan.side lemma.deriv)
      UnfoldingPlan.applyToLemmas (← UnfoldingPlan.plan facts requested) lemmas
    return (lemmas, inhs)
  let mut exposedDefinitions := exposedDefinitions
  for name in nestedDefinitions do
    unless exposedDefinitions.contains name do exposedDefinitions := exposedDefinitions.push name
  if exposedDefinitions.isEmpty then return (lemmas, inhs)
  trace[vampire.unfold] "Aligning selected facts with goal definitions: {exposedDefinitions}"
  -- Preserve the interface facts and add definitionally equal expanded
  -- copies only for the definitions opened in the goal. The original proof
  -- objects justify every copy; this introduces neither axioms nor hints.
  let mut expanded := #[]
  for lemma in lemmas do
    unless (lemma.type.find? fun expression =>
        expression.isConst && exposedDefinitions.contains expression.constName!).isSome do
      continue
    let copy ← liftMetaM do
      let type ← UnfoldingPlan.apply exposedDefinitions (← instantiateMVars lemma.type) (constructors := false)
      SourceNormalization.normalizeLemma { lemma with type }
    if copy.type == lemma.type || copy.type.sizeWithoutSharing > lemma.type.sizeWithoutSharing + 4096 then
      continue
    unless lemmas.any (·.type == copy.type) || expanded.any (·.type == copy.type) do
      let proof := FactReporting.markUnfolded exposedDefinitions copy.type copy.proof
      expanded := expanded.push { copy with proof }
  trace[vampire.unfold] "Added {expanded.size} definitionally expanded source facts"
  pure (lemmas ++ expanded, inhs)

end VampireHammer.Export.Internal
