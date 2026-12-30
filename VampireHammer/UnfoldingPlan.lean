import VampireHammer.Lemma
import VampireHammer.SourceNormalization
import VampireHammer.FactReporting

/-! A problem-level decision of which definitions to unfold.

`Plan` follows a goal from binder introduction to the normalized sources
and their ground instances. `UnfoldingPlan.Sources` builds it from selected
statements and makes application rules available before grounding. The
fixed-point pass below extends the same decisions when more facts are known.

A definition unfolded in one fact but folded in another separates the two
for the prover: `y ∈ f '' s` opened to `∃ x, x ∈ s ∧ f x = y` cannot meet a
fact about `f '' s`. Deciding per fact, under per-fact budgets, produces such
mixtures whenever two facts take different decisions. Following lean-auto's
`u[...]` instruction and the problem-wide lambda translation of Sledgehammer,
the decision is taken once per *symbol* for the whole problem:

* A definition is *planned* when one of its applications anywhere in the
  problem cannot be a first-order symbol application (a function or
  proposition argument, `SourceNormalization.hasHigherOrderArgument`), when
  it occurs on only one side of the problem (only in the hypotheses and the
  negated goal, or only in the explicit premises), where folded it could never
  meet the other side, or when the caller asks for it (definitions opened
  while introducing the goal).
* Planned definitions are unfolded in every fact, wherever they occur and
  whatever their arguments. Their bodies can expose further definitions; the
  plan is closed under this by iterating to a fixed point.
* A definition whose expansion somewhere would introduce a bound proof
  argument or a lambda over a proof of a bound-variable proposition, or grow a
  fact beyond a fixed bound, is rejected for the whole
  problem and stays folded everywhere. A definition that an explicit premise
  concludes (`IsSheaf` for `isSheaf_comp_of_isSheaf`) is never requested: the
  premise is stated in its terms.

Applications are found through class projections of concrete instances, so
`x ∈ s` at `Set α` is an application of `Set.Mem`. The symbol plan leaves
recursive definitions, matchers and quotient primitives folded. A separate
application rule computes a constructor branch or projection wherever it can
reduce. Unfolding is definitional; facts keep their proofs. -/

namespace VampireHammer.UnfoldingPlan

open Lean Meta

/-- A selected conclusion and its implication form, closed over the original
binders. This is a template, never a proof source. Only a matching fact from
the current collection may supply a proof. -/
structure Application where
  head : Name
  source : Expr
  params : Array Name
  expanded : Expr
  nested : Bool

/-- A comparison matched by a selected implication. The projection is
shared by orders on many types, so only protect this concrete field key. -/
structure Comparison where
  projection : Name
  key : Name
  rule : Application

/-- Decisions for one goal. The goal prefix is shared by every export
attempt. Source and ground passes extend their own immutable copy, so a
failed attempt cannot leak choices or metavariables into a retry. -/
structure Plan where
  /-- Heads already opened while introducing binders. -/
  opened : Array Name := #[]
  /-- User instructions have priority over automatic preservation. -/
  explicit : Array Name := #[]
  /-- Conclusion heads available from the selected theorems. -/
  folded : Array Name := #[]
  /-- Implications available from the selected theorems. -/
  applications : Array Application := #[]
  /-- Direct class conclusions used only to decide whether to expose
  hidden binders. They require no implication or extra export fact. -/
  directConclusions : Array Application := #[]
  comparison? : Option Comparison := none
  /-- Selected statements sharing higher-order arguments with a rule
  whose conclusion is the goal. Defer ground equations only if all of
  these statements survive translation. -/
  shared : Array DTr := #[]
  /-- Logical definitions under connectives in the prepared goal. -/
  nested : Array Name := #[]
  /-- Decisions accepted by the problem-wide pass so far. -/
  selected : Array Name := #[]

/-- A matched projection belongs to the current target. Other goals sharing
the same theorem statements must check their own operands. -/
def Plan.preserved (p : Plan) : Array Name :=
  match p.comparison? with
  | some c => p.folded.push c.projection
  | none => p.folded

def Plan.requested (p : Plan) : Array Name :=
  (p.opened ++ p.nested.filter (!p.opened.contains ·)).filter (!p.preserved.contains ·)

def Plan.recordOpening (p : Plan) (name : Name) : Plan :=
  if p.opened.contains name then p else { p with opened := p.opened.push name }

/-- Bounds: planned definitions, fixed-point rounds, expression growth of one
expansion, and expansions within one fact. -/
private def maxPlanned : Nat := 48
private def maxRounds : Nat := 8
def maxGrowth : Nat := 4096
private def maxSteps : Nat := 512
/-- Growth of one fact under the whole plan. -/
private def maxFactGrowth : Nat := 8192
private def constructorFuel : Nat := 12

private def excludedNames : Array Name := #[
  ``Not, ``Ne, ``Iff, ``And, ``Or, ``Exists, ``Eq, ``HEq, ``True, ``False, ``ite, ``dite,
  ``decide, ``Decidable.decide, ``id, ``outParam, ``optParam, ``autoParam, ``inferInstance,
  `inferInstanceAs]

/-- Non-recursive definitions other than instances, projections, matchers and
logical connectives. -/
def eligible (name : Name) : MetaM Bool := do
  -- Private definitions are ordinary definitions with mangled names.
  if excludedNames.contains name || (name.isInternalDetail && !isPrivateName name) ||
      (`Auto).isPrefixOf name then
    return false
  let env ← getEnv
  let some (.defnInfo info) := env.find? name | return false
  if (← isInstance name) || (← getProjectionFnInfo? name).isSome || isMatcherCore env name then
    return false
  -- Definitions that build instances (`Function.Injective.preorder`) are
  -- plumbing between a class operation and its field, not vocabulary.
  if ← forallTelescopeReducing info.type fun _ result => return (← isClass? result).isSome then
    return false
  -- A type definition (`NNReal`, `Set α`) is the type translation's to read
  -- through: opened in one fact and kept in another, one type would become
  -- two unrelated sorts (`Option NNReal` and `Option {r // 0 ≤ r}`).
  if ← forallTelescopeReducing info.type fun _ result => do
      let .sort level := result | return false
      return !level.isZero then
    return false
  -- A class abbreviation (`DecidableEq α`) stays folded, as in
  -- `Premise.normalize`: unfolded in one fact, its instances no longer share a
  -- sort with the folded instances of another.
  if ← forallTelescope info.type fun xs _ => do
      try return (← isClass? (mkAppN (mkConst name (info.levelParams.map Level.param)) xs)).isSome
      catch _ => return false then
    return false
  return (info.value.find? fun e => match e with
    | .const used _ => used == name || isAuxRecursor env used || isRecCore env used ||
        isMatcherCore env used || used == ``WellFounded.fix ||
        -- Quotient machinery behind a definition (`Quot.liftOn` in
        -- `Multiset.Mem`), not only the primitives themselves.
        (`Quot).isPrefixOf used || (`Quotient).isPrefixOf used ||
        (match env.find? used with | some (.quotInfo _) => true | _ => false)
    | _ => false).isNone

private def unfoldOnce (e : Expr) : MetaM (Option Expr) := do
  let some body ← withTransparency .all <| unfoldDefinition? e | return none
  return some (← Core.betaReduce body)

/-- Whether `e` may be an application handled by `step?`: a cheap filter. -/
private def candidateHead (e : Expr) : MetaM Bool := do
  let .const name _ := e.getAppFn | return false
  if SourceNormalization.logicalHeads.contains name then return false
  match (← getEnv).find? name with
  | some (.defnInfo _) => return true
  | _ => return false

/-- Look through wrappers to a match or projection. An unsuccessful probe
keeps the original application, including its wrappers. -/
private partial def computeConstructor? (e : Expr) (fuel : Nat)
    (allowProjection : Bool) : MetaM (Option Expr) := do
  let e := e.consumeMData.headBeta
  if fuel == 0 then return none
  let env ← getEnv
  match e.getAppFn with
  | .proj structureName field major =>
    let major ← withTransparency .default (whnf major)
    let some value ← projectCore? major field | return none
    let value := (mkAppN value e.getAppArgs).headBeta
    -- Class projections can expose the function implementing a match.
    -- Keep their symbol when following them exposes no computation.
    if let some reduced ← computeConstructor? value (fuel - 1) false then return some reduced
    return if allowProjection && !isClass env structureName then some value else none
  | .const name _ =>
    if excludedNames.contains name || (`Quot).isPrefixOf name || (`Quotient).isPrefixOf name then
      return none
    if isMatcherCore env name || isRecCore env name then
      return ← withTransparency .default (reduceRecMatcher? e)
    let some (.defnInfo _) := env.find? name | return none
    let some body ← withTransparency .default <|
        withOptions (smartUnfolding.set · false) (unfoldDefinition? e) | return none
    computeConstructor? body (fuel - 1) allowProjection
  | _ => return none

/-- Only probe definitions applied to a visible constructor, projections, or
a match already exposed by unfolding. The probe has its own fuel at each
application, independent of the order in which facts are translated. -/
def reduceConstructorApp? (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let ctor (arg : Expr) := match arg.getAppFn with
    | .const name _ => env.find? name |>.any (·.isCtor)
    | _ => false
  let projection ← match e.getAppFn with
    | .proj _ _ major => pure (ctor major)
    | .const name _ =>
      if excludedNames.contains name then pure false
      else if let some info ← getProjectionFnInfo? name then
        pure (!info.fromClass && (e.getAppArgs[info.numParams]?).any ctor)
      else pure false
    | _ => pure false
  unless projection || e.getAppArgs.any ctor ||
      e.getAppFn.constName?.any (fun n => isMatcherCore env n || isRecCore env n) do return none
  let some reduced ← computeConstructor? e constructorFuel projection | return none
  if reduced == e || reduced.sizeWithoutSharing > e.sizeWithoutSharing then return none
  unless ← withNewMCtxDepth (isDefEq e reduced) do return none
  return some reduced

private structure Expansion where
  key : Name
  body : Expr
  inlineProjection? : Option Name := none

/-- The definition applied by `e` and `e` with one layer of it expanded.
Class projections of concrete instances are reduced first; a projection whose
instance field is written inline (`le x y := ∀ v w, …`) is keyed by the
projection and the instance (`LE.le.SimpleGraph.instLE`). -/
private partial def expansion? (e : Expr) (fuel : Nat := 4) : MetaM (Option Expansion) := do
  let .const name _ := e.getAppFn | return none
  if ← eligible name then
    let some body ← unfoldOnce e | return none
    return some { key := name, body }
  if fuel == 0 then return none
  let some info ← getProjectionFnInfo? name | return none
  unless info.fromClass do
    -- A field of a constructed value, such as the `toFun` of `(1 : M →*₀ N)`
    -- behind its coercion: the projection of a constructor application.
    let some value := e.getAppArgs[info.numParams]? | return none
    let value ← whnfD value
    unless value.isAppOf info.ctorName do return none
    let some field := value.getAppArgs[info.numParams + info.i]? | return none
    let extra := e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs
    return some { key := name, body := (mkAppN field extra).headBeta }
  -- Instances built by definitions such as `Function.Injective.preorder`
  -- only reduce to their field at default transparency.
  let reduced? ← withTransparency .instances <| unfoldProjInst? e
  let reduced? ← match reduced? with
    | some reduced => pure (some reduced)
    | none => withTransparency .default <| unfoldProjInst? e
  let some reduced := reduced? | return none
  let reduced ← Core.betaReduce reduced
  if let some step ← expansion? reduced (fuel - 1) then return some step
  if reduced.getAppFn.isConstOf name then return none
  -- Only a field that opens to a formula or a function exposes structure.
  -- Another constant (`Nat.le` for `≤` on `ℕ`, an inductive predicate the
  -- prover interprets) or a literal (`0 : ℕ`) would only rename the symbol.
  let opens := match reduced.getAppFn with
    | .lam .. | .forallE .. => true
    | .const head _ => SourceNormalization.logicalHeads.contains head
    | _ => false
  unless opens do return none
  -- An instance whose field is written inline: one key per projection and
  -- instance, whatever the type of the application, so that `{a}` and
  -- `{a} x` at `Set` are decided together and `Finset`'s `{a}` separately.
  let .const instanceName _ := (e.getArg! info.numParams).getAppFn | return none
  return some { key := name ++ instanceName, body := reduced, inlineProjection? := some name }

def step? (e : Expr) (fuel : Nat := 4) : MetaM (Option (Name × Expr)) := do
  return (← expansion? e fuel).map fun step => (step.key, step.body)

/-- *Field equations*, for the `grind` unfolding mode: a class operation at a
concrete instance whose field is written inline (`S ≤ T` at `Subgroup G`,
through `PartialOrder.ofSetLike`), stated as its field there,
`∀ S T, S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → x ∈ T`, with the explicit arguments
generalized, by `rfl` (`Iff.rfl` for propositions). In `grind`, instances are
unfolded during matching; this is the equation form of that step. An
operation reaching a named definition instead (`s ≤ t` at `Set α` is
`Set.Subset s t`) is left to that definition's equation lemmas. At most
`limit` equations, as (statement, proof). -/
def fieldEquations (facts : Array Expr) (limit : Nat := 32) : MetaM (Array (Expr × Expr)) := do
  let original ← getLCtx
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let local_ (e : Expr) : Bool := !e.hasAnyFVar (!original.contains ·)
  -- `e` with its explicit non-type arguments generalized, as binders.
  let generalize (e : Expr) (k : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
    let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
    let rec go (i : Nat) (xs : Array Expr) (acc : Expr) : MetaM Unit := do
      if i < e.getAppNumArgs then
        let a := e.getAppArgs[i]!
        let explicit := info.paramInfo[i]?.any (·.binderInfo.isExplicit)
        if explicit && !(← isType a) && !(← isProof a) then
          -- The binder's type, which can depend on earlier generalized arguments.
          let .forallE _ type _ _ ← whnf (← inferType acc) | return
          withLocalDeclD `x type fun x => go (i + 1) (xs.push x) (mkApp acc x)
        else go (i + 1) xs (mkApp acc a)
      else k xs acc
    go 0 #[] e.getAppFn
  let visit (e : Expr) : MetaM Unit := do
    let .const name _ := e.getAppFn | return
    let some info ← getProjectionFnInfo? name | return
    unless info.fromClass && e.getAppNumArgs > info.numParams + 1 do return
    let shape ← do
      let fi ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
      pure <| mkAppN e.getAppFn (← e.getAppArgs.mapIdxM fun i a => do
        if fi.paramInfo[i]?.any (·.binderInfo.isExplicit) && !(← isType a) then
          return mkConst `_ else return a)
    if !local_ shape || (← seen.get).contains shape then return
    seen.modify (·.insert shape)
    let saved ← saveState
    try
      generalize e fun xs general => do
        let some (key, body) ← step? general | return
        -- An inline field: the key names no declaration of its own.
        if (← getEnv).contains key then return
        if (body.find? (·.isMVar)).isSome then return
        let prop ← isProp general
        let statement ← if prop then pure (mkIff general body) else mkEq general body
        let proof ← if prop then pure (mkApp (mkConst ``Iff.refl) general) else mkEqRefl general
        let statement ← mkForallFVars xs statement
        let proof ← mkLambdaFVars xs (← mkExpectedTypeHint proof (← instantiateForall statement xs))
        unless ← isDefEq (← inferType proof) statement do return
        unless local_ statement do return
        trace[vampire.unfold] "Field equation: {statement}"
        found.modify (·.push (statement, proof))
    catch _ => saved.restore
  for fact in facts do
    if (← found.get).size ≥ limit then break
    let _ ← Meta.transform fact (pre := fun e => do
      if (← found.get).size ≥ limit then return .done e
      try visit e catch _ => pure ()
      return .continue)
  found.get

/-- `∀ xs, a = a`, `∀ xs, a ↔ a` or `∀ xs, True`. -/
def isTautology (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => do
    if body.isTrue then return true
    if let some (_, lhs, rhs) := body.eq? then return lhs == rhs
    if let some (lhs, rhs) := body.iff? then return lhs == rhs
    return false

/-- A requested projection covers its inline fields at every instance.
Definition and field keys otherwise match exactly. -/
private def isPlanned (planned : Array Name) (e : Expr) (step : Expansion) : Bool :=
  planned.contains step.key || step.inlineProjection?.any planned.contains ||
    e.getAppFn.constName?.any planned.contains

/-- Use the same key for ground equations and expression rewriting, including
an inline field reached through a different class projection. -/
def Plan.selectedStep? (p : Plan) (e : Expr) : MetaM (Option (Name × Expr)) := do
  let some step ← expansion? e | return none
  unless isPlanned p.selected e step do return none
  return some (step.key, step.body)

/-- Eliminate a forwarding wrapper only when it is applied beyond its own
parameters to a predicate argument. A bare wrapped predicate can still
represent an opaque sort. -/
private def computePredicateWrapper? (e : Expr) : MetaM (Option Expr) := do
  let .app (.app ..) _ := e | return none
  let .const name _ := e.getAppFn | return none
  if excludedNames.contains name then return none
  let env ← getEnv
  let rec forwarded (name : Name) (fuel : Nat) : MetaM (Option (Nat × Nat)) := do
    let some (.defnInfo info) := env.find? name | return none
    let mut body := info.value.consumeMData
    if let .const alias _ := body then
      let fuel + 1 := fuel | return none
      if (← getReducibilityStatus name) == .irreducible then return none
      return ← forwarded alias fuel
    let mut arity := 0
    while let .lam _ _ next _ := body do
      arity := arity + 1
      if arity > 8 then return none
      body := next.consumeMData
    let .bvar index := body | return none
    unless index < arity && (← getReducibilityStatus name) != .irreducible do return none
    return some (arity, arity - index - 1)
  let some (arity, index) ← forwarded name 2 | return none
  let args := e.getAppArgs
  unless arity < args.size do return none
  let predicate := args[index]!
  unless (← inferType predicate).consumeMData.isForall do return none
  let result := (mkAppN predicate (args.extract arity args.size)).headBeta
  unless ← isProp result do return none
  unless ← withNewMCtxDepth (isDefEq e result) do return none
  return some result

/-- `type` with every application of a planned definition expanded, to the
bottom: bodies are traversed again, so nested planned definitions open too. -/
def apply (planned : Array Name) (type : Expr) (constructors : Bool := true) : MetaM Expr := do
  if planned.isEmpty && !constructors then return type
  let original := type
  let steps ← IO.mkRef maxSteps
  let type ← Meta.transform type (post := fun e => do
    if constructors then
      if let some reduced ← reduceConstructorApp? e then return .visit reduced
      if let some reduced ← computePredicateWrapper? e then return .visit reduced
      -- A projection may expose a predicate wrapper after its arguments
      -- have reduced. Compute the whole redex without opening membership
      -- on arbitrary sets, whose IR sort is opaque.
      if e.isAppOfArity ``Membership.mem 5 then
        let set := e.appFn!.appArg!
        let reduced? ← if set.isAppOfArity `Set.ofPred 2 then do
            -- Mathlib stores the predicate in a structure field. Check
            -- the membership instance before projecting that field.
            let body := (mkApp set.appArg! e.appArg!).headBeta
            if ← withNewMCtxDepth (isDefEq e body) then pure (some body) else pure none
          else do
            let some step ← (try expansion? e catch _ => pure none) | pure none
            computePredicateWrapper? step.body
        if let some reduced := reduced? then
          -- Expose logical structure and direct predicate variables.
          -- Leave named relations aligned with other membership facts.
          let head := reduced.getAppFn
          if reduced.isForall || head.isFVar ||
              head.constName?.any SourceNormalization.logicalHeads.contains then
            return .visit reduced
    if (← steps.get) == 0 then return .done e
    if planned.isEmpty then return .done e
    unless ← candidateHead e do return .done e
    let some step ← (try expansion? e catch _ => pure none) | return .done e
    unless isPlanned planned e step do return .done e
    steps.modify (· - 1)
    return .visit step.body)
  if planned.isEmpty && type == original then return original
  -- Definition bodies can carry metadata, which monomorphization rejects.
  let type := type.replace fun e => if let .mdata _ inner := e then some inner.consumeMData else none
  SourceNormalization.normalizeSyntax type

/-- `x` within a heartbeat budget for one fact; `fallback` if it fails or runs
out (`try` does not catch the heartbeat limit). -/
private def bounded (x : MetaM α) (fallback : α) : MetaM α := do
  let saved ← saveState
  tryCatchRuntimeEx (withMaxHeartbeats 4000 x) fun error => do
    if error.isInterrupt then throw error
    saved.restore
    pure fallback

/-- `type` with the plan applied, or unchanged if the expansion fails. -/
private def applyBounded (planned : Array Name) (type : Expr) (constructors : Bool := true) :
    MetaM Expr :=
  bounded (apply planned type constructors) type

/-- Use the plan's application rule on facts produced after source unfolding. -/
def reduceConstructors (type : Expr) : MetaM Expr := applyBounded #[] type

/-- Keep equations that relate two spellings when computing both sides
would erase the equation the prover needs for later instantiations. -/
def reduceConstructorFact (type : Expr) : MetaM Expr := do
  let reduced ← reduceConstructors type
  if reduced != type && (← isTautology reduced) then return type
  return reduced

/-- Hypotheses and the negated goal versus explicit premises (`❰term❱`).
Automatically added facts belong to neither side. -/
inductive Side where
  | local | premise | neutral
  deriving BEq, Inhabited

def Side.tag : Side → String
  | .local => "[local]"
  | .premise => "[premise]"
  | .neutral => "[neutral]"

def alignmentPrefix : String := "definition alignment "

partial def side : DTr → Side
  | .leaf label =>
    if label.startsWith "lctxLem " || label.startsWith "vampire required negated goal" ||
        label.startsWith (alignmentPrefix ++ Side.local.tag) then .local
    else if label.startsWith "❰" || label.startsWith "specialized " || label.startsWith (alignmentPrefix ++ Side.premise.tag) then .premise
    else .neutral
  | .node _ premises => premises.foldl (fun found deriv =>
      if found != .neutral then found else side deriv) .neutral

/-- How a definition occurs in the problem. -/
private structure Usage where
  blocked : Bool := false
  inLocal : Bool := false
  inPremise : Bool := false
  rejected : Bool := false
  /-- An explicit premise applies the definition to bound functions
  (`image₂ f s t` in `mem_image₂`): it is a lemma about the definition, which
  first-order renderings meet with the problem's lifted lambdas. -/
  characterized : Bool := false
  /-- A class operation at an instance that does not reduce (a polymorphic
  fact's `@LT.lt α inst`), keyed by the operation; never planned itself. -/
  generic : Bool := false
  /-- The class operation through whose concrete instance the definition was
  reached (`LT.lt` for `Nat.lt`). -/
  via : Option Name := none

/-- Whether `expression` binds a proof whose proposition depends on bound
variables in a lambda (`fun (h : t ∈ S) => …`, as in `⋂ t ∈ S, ↑t`). lean-auto
cannot abstract such a binder; a definition exposing one stays folded. -/
private def hasDependentProofLambda (expression : Expr) (original : LocalContext) : MetaM Bool := do
  let found ← IO.mkRef false
  let _ ← Meta.transform expression (pre := fun expression => do
    if ← found.get then return .done expression
    if let .lam _ type _ _ := expression then
      if type.hasAnyFVar (fun id => !original.contains id) then
        if ← (try Meta.isProp type catch _ => pure false) then
          found.set true
          return .done expression
    return .continue expression)
  found.get

/-- Choice operators. A definition whose body is built on one (`Real.pi` is
`2 * Classical.choose exists_cos_eq_zero`) is an implementation detail:
opening it only hides the facts stated about the definition itself. -/
private def choiceOperators : Array Name := #[
  `Classical.choose, `Classical.epsilon, `Classical.choice, `Classical.indefiniteDescription,
  `Classical.arbitrary, `Exists.choose, `Nonempty.some]

/-- Whether the expansion `body` of `e`, an application of `name`, opens an
implementation: it introduces a choice operator, or `name` is a noncomputable
value whose body goes through a subtype (`Real.arcsin` through
`Set.IccExtend` and an order isomorphism). -/
private def opensImplementation (name : Name) (e body : Expr) : MetaM Bool := do
  let introduces (constant : Name) : Bool :=
    (body.find? (·.isConstOf constant)).isSome && (e.find? (·.isConstOf constant)).isNone
  if choiceOperators.any introduces then return true
  -- Keep a unary wrapper around a one-field projection. Its argument
  -- supplies the domain for the checked injectivity law. Opening the
  -- wrapper can hide that argument behind an opaque dependent sort.
  if let .const projection _ := body.getAppFn then
    if let some info ← getProjectionFnInfo? projection then
      if !info.fromClass && body.getAppNumArgs == info.numParams + 1 &&
          e.isApp && body.appArg! == e.appArg! then
        if let some (.ctorInfo ctor) := (← getEnv).find? info.ctorName then
          if ctor.numFields == 1 then return true
  -- Only imported names are asked whether they are noncomputable. For a
  -- definition of the current file the answer is pending until its
  -- compilation, which runs in the task pool. Asking from a raced worker
  -- while the elaboration that waits for the race holds the pool's only
  -- thread (`-j 1`) would never return.
  let env ← getEnv
  return introduces ``Subtype.val && (env.getModuleIdxFor? name).isSome && isNoncomputable env name

/-- `type` in weak head normal form as the IR translation reads it: type
definitions (`CostructuredArrow S T := Comma …`, `Set α := α → Prop`) are
read through, except a set when sets are opaque. -/
private partial def irWhnf (type : Expr) (opaqueSets : Bool) : MetaM Expr := do
  let type ← whnfR type
  if type.isForall || (opaqueSets && type.isAppOfArity `Set 1) then return type
  let .const name _ := type.getAppFn | return type
  let some (.defnInfo _) := (← getEnv).find? name | return type
  let unfolded ← whnfD type
  if unfolded == type then return type
  irWhnf unfolded opaqueSets

/-- Whether two types are one type for the IR translation: definitionally
equal, with a set and a predicate kept apart when sets are opaque. -/
private partial def irTypeEq (a b : Expr) (opaqueSets : Bool) : MetaM Bool := do
  if a == b then return true
  let a ← irWhnf a opaqueSets
  let b ← irWhnf b opaqueSets
  match a, b with
  | .forallE _ d c _, .forallE _ d' c' _ =>
    if c.hasLooseBVars || c'.hasLooseBVars then
      return ← withNewMCtxDepth (isDefEq a b)
    irTypeEq d d' opaqueSets <&&> irTypeEq c c' opaqueSets
  | _, _ =>
    let setA := a.isAppOfArity `Set 1
    let setB := b.isAppOfArity `Set 1
    if setA != setB then return false
    if setA then return ← irTypeEq a.appArg! b.appArg! opaqueSets
    if a.getAppFn.isConst && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      for (x, y) in a.getAppArgs.zip b.getAppArgs do
        let same ← if ← isType x then irTypeEq x y opaqueSets
          else withNewMCtxDepth (isDefEq x y)
        unless same do return false
      return true
    withNewMCtxDepth (isDefEq a b)

/-- Whether the application `e` type-checks with the function types the IR
translation sees (`irWhnf`): with opaque sets, a set is not a function. -/
private def appliesFunction (e : Expr) (opaqueSets : Bool) : MetaM Bool := do
  let fn := e.getAppFn
  if fn.isLambda then return true
  let mut type ← instantiateMVars (← inferType fn)
  for arg in e.getAppArgs do
    type ← irWhnf type opaqueSets
    let .forallE _ _ body _ := type | return false
    type := body.instantiate1 arg
  return true

/-- Whether the expansion `body` of `e` keeps the types the prover sees.
With opaque sets the translation keeps a set distinct from its predicate.
The expansion must have the type of `e` as the translation reads types
(`irTypeEq`; type synonyms are read through), and apply only terms of
function type. -/
private def preservesTypes (e body : Expr) : MetaM Bool := do
  let opaqueSets := vampire.opaqueSets.get (← getOptions)
  let expected ← instantiateMVars (← inferType e)
  let actual ← instantiateMVars (← inferType body)
  unless ← irTypeEq expected actual opaqueSets do
    trace[vampire.unfold] "the expansion has type {actual}, not {expected}"
    return false
  -- An application that already applies a set (`Set.uIoo a b x`, as goal
  -- preparation leaves `x ∈ uIoo a b`) keeps that shape in its expansion
  -- (`Set.Ioo (a ⊓ b) (a ⊔ b) x`): only applications the expansion
  -- introduces count.
  let applied := !(← appliesFunction e opaqueSets)
  let wellTyped ← IO.mkRef true
  let _ ← Meta.transform body (pre := fun sub => do
    unless ← wellTyped.get do return .done sub
    if applied && sub == body then return .continue
    -- Only applications the expansion introduces count: a function that `e`
    -- already applies to as many arguments (`s a` and the nested `{a | …} a`
    -- in `{a | {a | s a ∧ t a} a ∧ r a} x`, at `x` after the expansion) is kept.
    if sub.isApp && (e.find? fun other =>
        other.isApp && other.getAppFn == sub.getAppFn &&
          other.getAppNumArgs == sub.getAppNumArgs).isSome then
      return .continue
    if sub.isApp && !(← appliesFunction sub opaqueSets) then
      trace[vampire.unfold] "the expansion applies a non-function: {sub}"
      wellTyped.set false
      return .done sub
    return .continue)
  wellTyped.get

/-- Expose a function that just reorders the indices of an argument.
For instance a column at `j` is `fun i => M i j`. Inspect the result
under its binders so the wrapper never has to be opened in unrelated
terms, and reject computations or changes of sort in the export. -/
def forwardedFunction? (e : Expr) : MetaM (Option Expr) := do
  let .const head _ := e.getAppFn | return none
  let args := e.getAppArgs
  unless args.all (·.isFVar) && (← getReducibilityStatus head) != .irreducible &&
      (← eligible head) do return none
  let type ← inferType e
  unless type.isForall && !(← isProp type) do return none
  forallBoundedTelescope type (some 3) fun xs rest => do
    if rest.isForall || rest.isSort then return none
    let body ← whnfD (mkAppN e xs)
    let fn := body.getAppFn
    unless fn.isFVar && args.contains fn do return none
    let indices := body.getAppArgs
    unless xs.all indices.contains && indices.all (fun i => xs.contains i || args.contains i) &&
        indices.toList.eraseDups.length == indices.size do return none
    let view ← Sym.etaReduceAll (← mkLambdaFVars xs body)
    unless (← preservesTypes e view) && (← isDefEq e view) do return none
    return some view

/-- Whether the function arguments of `e` (those `hasHigherOrderArgument`
objects to) are all variables bound in the fact, and there is one. -/
private def boundFunctionArguments (e : Expr) (original : LocalContext) : MetaM Bool := do
  let mut functionType ← inferType e.getAppFn
  let mut found := false
  for argument in e.getAppArgs do
    let .forallE _ _ body binder ← whnf functionType | return false
    functionType := body.instantiate1 argument
    if binder == .instImplicit then continue
    let type ← withTransparency .default <| whnf (← instantiateMVars (← inferType argument))
    unless type.isForall && !(← isProp type) do continue
    let .fvar x := argument.consumeMData | return false
    if original.contains x then return false
    found := true
  return found

/-- Record the definitions applied in `type`, a fact of side `factSide`. -/
private def scan (type : Expr) (factSide : Side)
    (usages : IO.Ref (Std.HashMap Name Usage)) : MetaM Unit := do
  let original ← getLCtx
  let _ ← Meta.transform type (pre := fun e => do
    unless ← candidateHead e do return .continue e
    let operation? ← match e.getAppFn with
      | .const head _ => do
        let some info ← getProjectionFnInfo? head | pure none
        pure (if info.fromClass && e.getAppNumArgs > info.numParams then some head else none)
      | _ => pure none
    let some (name, body) ← (try step? e catch _ => pure none) | do
      -- A class operation at an instance that does not reduce: once the fact
      -- is instantiated, it meets the operation's concrete definitions.
      if let some operation := operation? then
        let usage := (← usages.get).getD operation {}
        let inLocal := usage.inLocal || factSide == Side.local
        let inPremise := usage.inPremise || factSide == Side.premise
        usages.modify (·.insert operation { usage with generic := true, inLocal, inPremise })
      return .continue e
    let usage := (← usages.get).getD name {}
    let usage := if operation?.isSome && name != operation?.get! then { usage with via := operation? }
      else usage
    let blocked ← pure usage.blocked <||> SourceNormalization.hasHigherOrderArgument e
    let characterized ← pure usage.characterized <||>
      (pure (factSide == Side.premise) <&&> boundFunctionArguments e original)
    let rejected ← pure usage.rejected <||>
      pure (body.sizeWithoutSharing > e.sizeWithoutSharing + maxGrowth) <||>
      SourceNormalization.hasBoundProofArgument body original <||>
      hasDependentProofLambda body original <||>
      (do
        let implementation ← opensImplementation name e body
        if implementation then
          trace[vampire.unfold] "{name} opens an implementation: {body}"
        pure implementation) <||>
      (do
        let preserved ← preservesTypes e body
        unless preserved do
          trace[vampire.unfold] "{name} changes the types the prover sees: {e} ↦ {body}"
        pure !preserved)
    let inLocal := usage.inLocal || factSide == Side.local
    let inPremise := usage.inPremise || factSide == Side.premise
    usages.modify (·.insert name { usage with blocked, characterized, rejected, inLocal, inPremise })
    return .continue e)

/-- The definitions to unfold in the problem `facts`, see the module comment.
A definition is planned when an application cannot be first-order, when it is
`requested`, or when it occurs on only one side of the problem: folded there,
it could never meet the other side. -/
def plan (facts : Array (Expr × Side)) (requested : Array Name := #[])
    (keep? : Option Name := none) (rounds := maxRounds) : MetaM (Array Name) := do
  let mut planned := requested
  let mut rejected : Array Name := #[]
  let mut current ← facts.mapM fun (type, factSide) => return (← reduceConstructors type, factSide)
  for round in [:rounds] do
    let usages ← IO.mkRef ({} : Std.HashMap Name Usage)
    for (type, factSide) in current do
      bounded (scan type factSide usages) ()
    let byName ← usages.get
    let usages := byName.toArray.filter (!·.2.generic)
    -- A definition reached through a class operation that some fact uses at
    -- a generic instance is not one-sided: folded, it meets that fact once
    -- the fact is instantiated, on whichever side it is.
    let usages := usages.map fun (name, usage) =>
      if (usage.via >>= byName.get?).isSome then (name, { usage with inLocal := true, inPremise := true })
      else (name, usage)
    -- A projection request must not bypass a rejection of its concrete
    -- field. In particular, applying a set as a function changes its IR sort.
    let mut newlyRejected := #[]
    for (name, usage) in usages do
      unless usage.rejected do continue
      if !rejected.contains name then newlyRejected := newlyRejected.push name
      if let some op := usage.via then
        if !rejected.contains op then newlyRejected := newlyRejected.push op
    rejected := rejected ++ newlyRejected
    -- A definition already unfolded elsewhere cannot be withdrawn piecemeal:
    -- start over from the original facts without it.
    if newlyRejected.any planned.contains then
      planned := planned.filter (!rejected.contains ·)
      current ← facts.mapM fun (type, factSide) => return (← applyBounded planned type, factSide)
      continue
    -- Premises may already meet through a common definition even if it
    -- is absent from the goal. Preserve that link unless unfolding is needed
    -- to remove a higher-order argument.
    let mut mentioned : Std.HashSet Name := {}
    let mut shared : Std.HashSet Name := {}
    for (statement, side) in current do
      if side != .premise then continue
      for head in statement.getUsedConstants do
        if mentioned.contains head then shared := shared.insert head
        mentioned := mentioned.insert head
    let open? (usage : Usage) (name : Name) :=
      -- Guarded carriers export bounds using strict comparison. Opening
      -- Nat.lt to Nat.succ and Nat.le disconnects those bounds from goals.
      name != ``Nat.lt && keep? != some name && !usage.rejected && !rejected.contains name && !planned.contains name
    -- A definition only the premises use waits while a one-sided definition
    -- of the hypotheses and the goal that opens now refers to it: that
    -- expansion is stated in the premises' vocabulary (`s ⊻ t` is
    -- `image₂ (· ⊔ ·) s t`, which `mem_image₂` describes) and may meet it.
    let env ← getEnv
    let localOnly := usages.filterMap fun (name, usage) =>
      if open? usage name && usage.inLocal && !usage.inPremise then some name else none
    let referenced := localOnly.foldl (fun acc name =>
      match env.find? name with
      | some (.defnInfo info) => info.value.getUsedConstants.foldl (fun acc c => acc.insert c) acc
      | _ => acc) ({} : Std.HashSet Name)
    let additions := usages.filterMap fun (name, usage) =>
      if open? usage name && ((usage.blocked && !usage.characterized) || (usage.inLocal != usage.inPremise &&
          (usage.inLocal || (!referenced.contains name && !shared.contains name)))) then some name else none
    -- Each expansion is bounded, but a chain of them (`IsSheaf`, `IsSheafFor`,
    -- `FamilyOfElements`, …) can still blow a fact up: reject a definition
    -- whose expansion, with the plan so far, grows a fact beyond the bound.
    let mut accepted := #[]
    for name in additions do
      let mut grows := false
      for ((type, _), (original, _)) in current.zip facts do
        unless (type.find? fun e => e.getAppFn.isConstOf name).isSome do continue
        let expanded ← applyBounded (planned.push name) type
        if expanded.sizeWithoutSharing > original.sizeWithoutSharing + maxFactGrowth then
          grows := true
          break
      if grows then rejected := rejected.push name else accepted := accepted.push name
    let additions := accepted
    -- Check the initial requests on the original occurrences first. Even
    -- when there are no other additions, scan their bodies in the next round.
    if additions.isEmpty && (round != 0 || planned.isEmpty) then break
    if planned.size + additions.size > maxPlanned then
      trace[vampire.unfold] "Unfolding plan is full; keeping {additions} folded"
      break
    planned := planned ++ additions
    if round + 1 == rounds then break
    current ← facts.mapM fun (type, factSide) => return (← applyBounded planned type, factSide)
  trace[vampire.unfold] "Unfolding plan: {planned}; kept folded: {rejected}"
  return planned

/-- Instantiate the same requests on the vocabulary visible in this phase.
Recheck existing choices against new occurrences before expanding them. -/
def Plan.resolve (p : Plan) (facts : Array (Expr × Side)) (rounds := maxRounds) : MetaM Plan := do
  let seed := p.selected ++ p.requested.filter (!p.selected.contains ·)
  let keep? := p.comparison?.map (·.key)
  return { p with selected := ← plan facts (seed.filter (some · != keep?)) keep? rounds }

def Plan.resolveLemmas (p : Plan) (lemmas : Array Lemma) (rounds := maxRounds) : MetaM Plan :=
  p.resolve (lemmas.map fun fact => (fact.type, side fact.deriv)) rounds

/-- Apply a plan to source facts, which keep their proofs (the expansion is
definitional). Facts that become tautologies are dropped. -/
def applyToLemmas (planned : Array Name) (lemmas : Array Lemma) :
    MetaM (Array Lemma) := do
  lemmas.filterMapM fun lemma => do
    let type ← applyBounded planned lemma.type
    let type ← if type != lemma.type && (← isTautology type) then
        applyBounded planned lemma.type (constructors := false)
      else pure type
    if type == lemma.type then return some lemma
    trace[vampire.unfold] "Planned unfolding of {lemma.deriv}: {type}"
    if ← isTautology type then return none
    -- Expansions can bind subtype elements (`Set.range` of a function on `↥s`).
    let proof := FactReporting.markUnfolded planned type lemma.proof
    return some (← SubtypeRelativization.relativize { lemma with type, proof })

/-- Ground alignment is additive. Keep each original fact and add a checked
copy only when a planned expansion exposes a new statement. -/
def Plan.instantiatedCopies (p : Plan) (facts : Array Lemma) :
    MetaM (Array Lemma) := do
  let planned := p.selected
  let mut copies := #[]
  for fact in facts do
    let type ← applyBounded planned fact.type
    if type == fact.type || (← isTautology type) || facts.any (·.type == type) ||
        copies.any (·.type == type) then
      continue
    let label := s!"{alignmentPrefix}{(side fact.deriv).tag} {planned.toList} in {fact.deriv}"
    copies := copies.push (← SubtypeRelativization.relativize
      ⟨⟨FactReporting.markUnfolded planned type (← mkExpectedTypeHint fact.proof type), type, .leaf (label.take 300).toString⟩, #[]⟩)
  trace[vampire.unfold] "Expanded {copies.size} instantiated facts with {planned}"
  return copies

end VampireHammer.UnfoldingPlan
