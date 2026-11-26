import VampireHammer.Lemma
import VampireHammer.Export.StructureProjections

/-! Checked injectivity and distinctness laws for constructor symbols occurring
in the source. These use the inductive's no-confusion principle, not named
injectivity lemmas. -/

namespace VampireHammer.Export.ConstructorFacts

open Lean Meta

def labelPrefix : String := "constructor law "

/-- Generate one implication per independent data field. Dependent fields and
proof fields and type-valued fields are left to the existing encoding rather
than approximated. -/
private def injectivityLaws (constructor : Expr) : MetaM (Array Lemma) := do
  let type ← inferType constructor
  forallTelescopeReducing type fun left _ => do
    if left.isEmpty || left.size > 8 then return #[]
    -- Reusing the function telescope is only valid for independent fields.
    for field in left do
      let fieldType ← inferType field
      if fieldType.hasAnyFVar (fun id => left.any (·.fvarId! == id)) then
        return #[]
      -- Quantifying over types, including type-valued function fields, would
      -- introduce bound type arguments that Auto cannot monomorphize.
      if ← forallTelescopeReducing fieldType fun _ result => pure result.isSort then
        return #[]
    forallTelescopeReducing type fun right _ => do
      let equality ← mkEq (mkAppN constructor left) (mkAppN constructor right)
      let mut result := #[]
      for i in [:left.size] do
        if ← isProof left[i]! then continue
        let conclusion ← mkEq left[i]! right[i]!
        let law ← withLocalDeclD `sameConstructor equality fun h =>
          mkForallFVars (left ++ right ++ #[h]) conclusion
        let saved ← saveState
        try
          let goal ← mkFreshExprMVar law .syntheticOpaque
          let (variables, body) ← goal.mvarId!.introN (2 * left.size + 1)
          match ← Lean.Meta.injection body variables.back! with
          | .solved => pure ()
          | .subgoal remaining _ _ => remaining.assumption
          let proof ← instantiateMVars goal
          if ← (pure proof.hasMVar <||> (do return !(← isTypeCorrect proof))) then
            throwError "incomplete constructor injectivity certificate"
          result := result.push ⟨⟨proof, law, .leaf s!"{labelPrefix}{constructor} field {i}"⟩, #[]⟩
        catch _ => saved.restore
      return result

/-- Whether a field quantifies over types. Auto cannot monomorphize the bound
type arguments such a law would introduce. -/
private def isTypeValued (field : Expr) : MetaM Bool := do
  forallTelescopeReducing (← inferType field) fun _ result => pure result.isSort

/-- `∀ fields, left fields ≠ right fields` for two different constructors with
the same parameters, closed by no-confusion. Without these laws distinct
constructors are unrelated TF0 constants, and the prover may identify them. -/
private def distinctnessLaw (left right : Expr) : MetaM (Option Lemma) := do
  forallTelescopeReducing (← inferType left) fun leftFields _ => do
  forallTelescopeReducing (← inferType right) fun rightFields _ => do
    let fields := leftFields ++ rightFields
    if fields.size > 8 then return none
    if ← fields.anyM isTypeValued then return none
    let difference := mkNot (← mkEq (mkAppN left leftFields) (mkAppN right rightFields))
    let law ← mkForallFVars fields difference
    let goal ← mkFreshExprMVar law .syntheticOpaque
    let (variables, body) ← goal.mvarId!.introN (fields.size + 1)
    let .solved ← Lean.Meta.injection body variables.back!
      | throwError "constructors {left} and {right} were not separated by no-confusion"
    let proof ← instantiateMVars goal
    if ← (pure proof.hasMVar <||> (do return !(← isTypeCorrect proof))) then
      throwError "incomplete constructor distinctness certificate"
    return some ⟨⟨proof, law, .leaf s!"{labelPrefix}{left} ≠ {right}"⟩, #[]⟩

/-- Pairwise distinctness of all constructors of an inductive instance, given
as `(inductive name, universe levels, parameters)`. Indexed families are
skipped: their constructors can target different index values and types. -/
private def distinctnessLaws (family : Name × List Level × Array Expr) :
    MetaM (Array Lemma) := do
  let (name, levels, parameters) := family
  let some (.inductInfo info) := (← getEnv).find? name | return #[]
  if info.numIndices != 0 || info.ctors.length > 8 then return #[]
  let constructors := info.ctors.toArray.map fun ctor => mkAppN (mkConst ctor levels) parameters
  let mut laws := #[]
  for i in [:constructors.size] do
    for j in [i + 1:constructors.size] do
      let saved ← saveState
      try
        if let some law ← distinctnessLaw constructors[i]! constructors[j]! then
          laws := laws.push law
      catch _ => saved.restore
  return laws

/-- `∀ fields, proj (mk fields) = field` for each independent data field of a
structure constructor, by `rfl`. A prover that sees the constructor and the
projection as unrelated symbols needs these to compute a projection of a
constructor application, for example to instantiate `∀ p, p = (f, a) → P p.1`.
The `vampire` route gets them from its first-order encoding instead. -/
private def projectionLaws (constructor : Expr) : MetaM (Array Lemma) := do
  let .const name _ := constructor.getAppFn | return #[]
  let some (.ctorInfo info) := (← getEnv).find? name | return #[]
  let some _ := getStructureInfo? (← getEnv) info.induct | return #[]
  forallTelescopeReducing (← inferType constructor) fun fields _ => do
    if fields.isEmpty || fields.size > 8 then return #[]
    if ← fields.anyM isTypeValued then return #[]
    -- Quantifying over a field whose type depends on another field (a proof
    -- field `∀ x, mapping x = …`) leaves the first-order fragment; such
    -- structures get ground laws (`groundProjectionLaws`) instead.
    for field in fields do
      if (← inferType field).hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then return #[]
    let value := mkAppN constructor fields
    let mut result := #[]
    for (field, i) in (getStructureFields (← getEnv) info.induct).zipIdx do
      let some argument := fields[i]? | break
      if ← isProof argument then continue
      if (← inferType argument).hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then continue
      let saved ← saveState
      try
        let projection ← mkProjection value field
        let law ← mkForallFVars fields (← mkEq projection argument)
        let proof ← mkLambdaFVars fields (← mkEqRefl argument)
        unless ← isDefEq (← inferType proof) law do throwError "projection law is not definitional"
        result := result.push ⟨⟨proof, law, .leaf s!"{labelPrefix}{constructor} projection {field}"⟩, #[]⟩
      catch _ => saved.restore
    return result

/-- `proj (mk args) = arg` for each data field of a closed structure
constructor application of the source, by `rfl`. Unlike `projectionLaws`
these need no quantifier over the fields, so a proof field whose type
depends on a data field (`property : ∀ x, mapping x = mapping x`) is no
obstacle. -/
private def groundProjectionLaws (application : Expr) : MetaM (Array Lemma) := do
  let .const name _ := application.getAppFn | return #[]
  let some (.ctorInfo info) := (← getEnv).find? name | return #[]
  let some _ := getStructureInfo? (← getEnv) info.induct | return #[]
  let args := application.getAppArgs.extract info.numParams application.getAppNumArgs
  let mut result := #[]
  for (field, i) in (getStructureFields (← getEnv) info.induct).zipIdx do
    let some argument := args[i]? | break
    if ← isProof argument then continue
    if ← isType argument then continue
    let saved ← saveState
    try
      let law ← mkEq (← mkProjection application field) argument
      let proof ← mkEqRefl argument
      unless ← isDefEq (← inferType proof) law do throwError "projection law is not definitional"
      result := result.push ⟨⟨proof, law, .leaf s!"{labelPrefix}{application} projection {field}"⟩, #[]⟩
    catch _ => saved.restore
  return result

/-- `∀ s t : S, proj₁ s = proj₁ t → … → s = t` over the data fields of a
structure, certified by cases and proof irrelevance
(`StructureProjections.proveExtensionality?`). A field whose type depends on
the structure value prevents the law. -/
private def extensionalityLaw (type : Expr) : MetaM (Option Lemma) := do
  let .const name _ := (← whnfR type).getAppFn | return none
  let some _ := getStructureInfo? (← getEnv) name | return none
  let fields := getStructureFields (← getEnv) name
  if fields.isEmpty || fields.size > 8 then return none
  withLocalDeclD `left type fun left => withLocalDeclD `right type fun right => do
    let mut premises := #[]
    for field in fields do
      let l ← mkProjection left field
      let fieldType ← inferType l
      if ← isProp fieldType then continue
      if fieldType.hasAnyFVar (· == left.fvarId!) then return none
      if ← forallTelescopeReducing fieldType fun _ result => pure result.isSort then return none
      premises := premises.push (← mkEq l (← mkProjection right field))
    if premises.isEmpty then return none
    let conclusion ← mkEq left right
    let law ← mkForallFVars #[left, right] (premises.foldr (fun p q => mkForall `_ .default p q) conclusion)
    let some proof ← StructureProjections.proveExtensionality? law | return none
    return some ⟨⟨proof, law, .leaf s!"{labelPrefix}{type} extensionality"⟩, #[]⟩

/-- Inspect only constructor applications present in the requested source.
With `projections`, structure constructors also get their projection laws.
Parameters must belong to the caller's context: binders opened temporarily
while walking a formula cannot escape into an exported law. -/
def collect (sources : Array Lemma) (projections : Bool := false) :
    MetaM (Array Lemma) := do
  let original ← getLCtx
  let mut constructors : Array Expr := #[]
  -- Closed constructor applications, for ground projection laws.
  let mut applications : Array Expr := #[]
  for source in sources do
    let sourceType ← instantiateMVars source.type
    let scan : StateRefT (Array Expr × Array Expr) MetaM Expr :=
      Meta.transform sourceType (post := fun expression => do
      if (← get).1.size >= 16 then return .done expression
      let .const name _ := expression.getAppFn | return .done expression
      let some (.ctorInfo info) := (← getEnv).find? name | return .done expression
      let args := expression.getAppArgs
      unless args.size == info.numParams + info.numFields do return .done expression
      let constructor := mkAppN expression.getAppFn (args.extract 0 info.numParams)
      unless (collectFVars {} constructor).fvarIds.all original.contains do
        return .done expression
      modify fun ((found, applied) : Array Expr × Array Expr) =>
        let found := if found.contains constructor then found else found.push constructor
        let closed := (collectFVars {} expression).fvarIds.all original.contains &&
          !expression.hasLooseBVars
        let applied := if closed && !applied.contains expression && applied.size < 16 then
          applied.push expression else applied
        (found, applied)
      return .done expression)
    let (_, (found, applied)) ← scan.run (#[], #[])
    for constructor in found do
      if constructors.size >= 16 then break
      unless constructors.contains constructor do constructors := constructors.push constructor
    for application in applied do
      if applications.size >= 16 then break
      unless applications.contains application do applications := applications.push application
  let mut laws := #[]
  let mut families : Array (Name × List Level × Array Expr) := #[]
  for constructor in constructors do
    let saved ← saveState
    try laws := laws ++ (← injectivityLaws constructor)
    catch _ => saved.restore
    if projections then
      let saved ← saveState
      try laws := laws ++ (← projectionLaws constructor)
      catch _ => saved.restore
    let .const name levels := constructor.getAppFn | continue
    let some (.ctorInfo info) := (← getEnv).find? name | continue
    let family := (info.induct, levels, constructor.getAppArgs)
    if families.size < 4 && !families.contains family then families := families.push family
  for family in families do
    laws := laws ++ (← distinctnessLaws family)
  if projections then
    for application in applications do
      let saved ← saveState
      try laws := laws ++ (← groundProjectionLaws application)
      catch _ => saved.restore
    let mut structures : Array Expr := #[]
    for constructor in constructors do
      let saved ← saveState
      try
        let type ← forallTelescopeReducing (← inferType constructor) fun fields result => do
          if result.hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then
            throwError "dependent structure type"
          pure result
        if structures.contains type then continue
        structures := structures.push type
        if let some law ← extensionalityLaw type then laws := laws.push law
      catch _ => saved.restore
  return laws

end VampireHammer.Export.ConstructorFacts
