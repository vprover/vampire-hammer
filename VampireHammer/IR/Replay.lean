import VampireHammer.Lemma
import VampireHammer.IR.Proof.Validate
import VampireHammer.Backend
import VampireHammer.Backend_Skolemization
import VampireHammer.Backend_Preprocessing
import VampireHammer.Export.Inhabitation
import VampireHammer.EmptyDomains

/-!
# Replay of decoded IR proofs

Reconstructs a decoded Vampire proof as a Lean proof of `False`, using the same
inference handlers (`Backend.reconstruct`).

**Local signature.** The proof is first built over
an isolated signature: every rendered sort and symbol is a local variable named
by its TPTP name, and every used fact is a local hypothesis. Handlers therefore
see opaque, readable symbols, and certificate terms such as unifier bindings
resolve through the name table. A polymorphic symbol is a local of type
`∀ (T₀ … : Type), τ`, so the TF1/TH1 application `c(T, x)` is ordinary
application. Once the refutation is complete, the locals are instantiated with
their real Lean meanings and the facts with their proofs. That final
application is checked by definitional unfolding (beta reduction, and
universe instantiation of polymorphic source lemmas).

**Nonempty types.** TPTP types are nonempty, and Vampire relies on it, for
example to Skolemize `∀ T (l : list T), ∃ x : T, …` with `sK : ∀ T, list T → T`,
a function that cannot exist for an empty `T`. The local signature therefore
interprets every IR type as a `NonemptyType`: type parameters are
`(X : NonemptyType)` with occurrences `X.type`, a sort is a local
`s : NonemptyType`, and a type constructor a local
`c : NonemptyType → … → NonemptyType`. Instantiating a sort with its real type
needs a `Nonempty` instance, or a term of that type in the local context.
A sort in `Sort u` cannot be a `NonemptyType`; it is a plain local `s : Sort u`
that gets a local instance `Nonempty s` when replay can show it inhabited.

**Universes.** Type parameters range over nonempty types in `Type`. A source
lemma whose type parameters live in other universes is instantiated at `Type`;
a local hypothesis whose type parameters are fixed at another universe is
rejected.

**Prover symbols.** Skolem functions are bound by `let` at their `skolemize`
step. Their value is normally a local Hilbert epsilon function, with type
inferred from the parent: one argument per enclosing universal variable (type
parameters first) and the existential variable's type as codomain. Vampire's
declaration only serves as a cross-check.

**Definitions.** A symbol introduced by formula naming, general splitting,
inequality splitting, an equality proxy or a function definition is bound by
`let` at its definition step, to the formula it names: the definition's own
formula is read as `sP(x̄) ↔ φ` (the shapes of `definitionShape?`), and the
value abstracts `φ` over the symbol's type and term arguments. Like Skolem
functions, these symbols stay folded for ordinary rules. Conditional
(`fool_ite`) definitions are not supported yet.

**FOOL.** The built-in conditional is interpreted as `Bool.ite'`
(`localIte`), as the backend's FOOL handlers expect; facts are transported
from the source's `ite` with `ite_eq_ite'`. `fool_ite_definition` names a
conditional read off its two complementary branches, and
`fool_formula_definition` (`φ ⇔ ($true = bG(x̄))`) names `φ`.

**Datatypes.** The laws of the problem's datatypes (`Role.law`,
`IR/Datatypes.lean`) are local hypotheses `lawᵢ` like facts, instantiated at
every rendered ground instance in monomorphic dialects. The handlers of
Vampire's datatype rules receive them (`RuleInput.datatypeLaws`), and only
those rules' `grind` fallback sees them. The Skolem constants of an induction
formula, which NewCNF introduces in a `cnf_transformation`, are bound there
like those of a `skolemize` step.

**AVATAR.** A split atom is bound by `let` at its `avatar_definition` step
`spl ↔ component`. Ordinary rules may unfold it,
and it is passed to the handlers as an AVATAR atom. The decoder collapses the
SAT trail into the `avatar_sat_refutation` step, which the backend checks by
unit propagation or refutes with its own SAT check.

**Instance-erased sorts** (`vampire.irEraseInstanceSorts`). In polymorphic
dialects the local of an erased sort takes its instances after its type
arguments, `MulAction : (G A : NonemptyType) → Monoid G → Type`, so the local
signature is dependent. A symbol's type gets its instances from the
annotations reification recorded (`IR.Annotations`), a ground occurrence from
`Signature.groundInstances`, and an occurrence in one of Vampire's formulas,
which records none, a metavariable that type-checking the formula assigns
(`solveHoles`).
-/

namespace VampireHammer.Replay

open Lean

/-- Record the dialect of a refutation in the accepted proof. Failed
attempts and successful searches discarded during backtracking leave no mark. -/
theorem firstOrderRefutation (proof : False) : False := proof
theorem higherOrderRefutation (proof : False) : False := proof

/-- Keep the original Hammer adapter interface. Inspect direct references
only, so using a previously proved theorem does not count as a replay. -/
def reconstructionModes (proof : Expr) : Array String := Id.run do
  let names := proof.getUsedConstants
  let mut modes := #[]
  if names.contains ``firstOrderRefutation then modes := modes.push "fo"
  if names.contains ``higherOrderRefutation then modes := modes.push "ho"
  return modes

end VampireHammer.Replay

namespace VampireHammer.IR

/-- TPTP types are nonempty; the IR replay represents them as `NonemptyType`s. -/
instance nonemptyTypeNonempty (α : NonemptyType.{u}) : Nonempty α.type := α.property

/-- A source conditional as the local signature's `ite'`. The instance is
implicit, not instance-implicit, so that `simp` unifies it with the source's
instance instead of synthesizing one. -/
theorem ite_eq_ite' {α : Sort u} (c : Prop) {h : Decidable c} (a b : α) :
    @ite α c h a b = VampireHammer.Bool.ite' c a b := by
  rw [VampireHammer.Bool.ite_simp]

namespace Replay

open Lean Meta
open VampireHammer.Backend
open VampireHammer.IR.Proof

/-- A replayed step, as later steps need it. -/
private structure Replayed where
  step : Backend.Step
  target : Expr
  clauseForm : Bool
  clauseLiterals? : Option (Array Expr)
  proof : Expr

/-- The local of a rendered sort or type constructor. `nonempty` records
whether it is `NonemptyType`-valued; a sort whose real type is not known to be
nonempty is a plain `Type`-valued local instead, so replay never assumes that
it is inhabited. -/
private structure SortLocal where
  local_ : Expr
  nonempty : Bool
  /-- The universe `u` of a nonempty sort, which is a `NonemptyType.{u}`. -/
  level : Level := .zero

/-- The type a sort local denotes at nonempty type arguments. -/
private def SortLocal.apply (entry : SortLocal) (args : Array Expr) : Expr :=
  let applied := mkAppN entry.local_ args
  if entry.nonempty then mkApp (mkConst ``NonemptyType.type [entry.level]) applied else applied

/-- Evidence that the local context makes a type nonempty, used for sorts
without an instance: local values, existential hypotheses, local
`Nonempty`/`Inhabited` instances and fields of local structures, also through
local functions (`Export.Internal.localWitnessCandidates`). -/
structure Inhabitants where
  /-- Inhabitants supplied by hints. -/
  hints : Array Expr := #[]
  /-- Candidate values from the local context. -/
  candidates : Array Expr := #[]
  /-- Proofs from the actual export, including selected membership facts. -/
  properties : Array Expr := #[]
  budget : IO.Ref Nat

/-- Fixed inputs of one replay. -/
private structure Context where
  proof : DecodedProof
  polymorphic : Bool
  /-- Rendered sorts and symbols: `(id, ground arguments)` (monomorphic
  dialects) or `(id, [])` (polymorphic dialects) to their local. -/
  tycons : Std.HashMap (Nat × List Ty) SortLocal
  consts : Std.HashMap (Nat × List Ty) Expr
  /-- Local hypotheses of the used facts, by fact index. -/
  facts : Std.HashMap Nat Expr
  /-- Witnesses introduced by withSorts, shared by every inference. -/
  sortInhabitants : Array Expr := #[]
  /-- Local hypotheses of the datatype laws. -/
  laws : Array Expr := #[]
  cnfCache : IO.Ref (Std.HashMap String (Option (Array (Expr × Expr))))
  /-- The first `consistent_polarity_flipping` step and the predicates it
  flips, keyed like `consts` (see `polarityFlips`). -/
  flips : Option (String × Array (Nat × List Ty)) := none
  /-- Inhabitants stated over the rendered sorts (the problem's constants and
  the sorts' elements), for type arguments in polymorphic dialects: with a
  possibly empty `α`, `t0__ → t1__` is inhabited only by a constant such as `f`. -/
  evidence? : Option Inhabitants := none

private structure State where
  index : Nat := 0
  replayed : Std.HashMap String Replayed := {}
  finalProof? : Option Expr := none
  /-- `let`-bound prover symbols, by IR constant. -/
  proofLocals : Std.HashMap Nat Expr := {}
  /-- TPTP name table for certificate terms. -/
  symbols : Std.HashMap String Expr
  /-- Prover-symbol `let`s that ordinary rules must not unfold. -/
  folded : FVarIdSet := {}
  /-- AVATAR split atoms (`let`s of their components); ordinary rules may
  unfold them. -/
  avatarAtoms : Array Expr := #[]
  /-- Flipped predicates, from the first flipping step on: `fun x̄ => ¬ p x̄`. -/
  flipped : Std.HashMap (Nat × List Ty) Expr := {}

/-- `NonemptyType.{0}`, the range of IR types in the local signature. -/
private def nonemptyType : Expr := mkConst ``NonemptyType [Level.zero]

/-- The underlying type `α.type` of a nonempty type. -/
private def typeOf (α : Expr) : Expr := mkApp (mkConst ``NonemptyType.type [Level.zero]) α

/-- The universe `u` of a type `τ : Type u`; `none` for a proposition. -/
private def universeOf? (τ : Expr) : MetaM (Option Level) := do
  let .sort level ← whnfD (← inferType τ) | return none
  return level.dec

/-- Check an optional witness in the current replay context. In particular a
coercion or instance with pending assignments cannot escape a failed probe. -/
private def checkedEvidence? (expected : Expr) (find : MetaM (Option Expr)) :
    MetaM (Option Expr) := do
  let saved ← saveState
  try
    if let some result ← find then
      let result ← instantiateMVars result
      let context ← getLCtx
      unless result.hasMVar || result.hasLooseBVars || result.hasSorry ||
          (collectFVars {} result).fvarIds.any (!context.contains ·) do
        if ← isDefEq (← inferType result) expected then
          Meta.check result
          return some result
  catch error =>
    if error.isInterrupt || error.isRuntime then
      saved.restore
      throw error
  saved.restore
  return none

/-- Unfolding can erase the name of a range and hence its registered
Nonempty instance. An inhabitant of the source gives a checked element
of {x // ∃ y, f y = x}, also when the equality is reversed. -/
private def rangeElement? (base pred : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `x base fun x => do
    let property ← whnfD (mkApp pred x)
    unless property.isAppOfArity ``Exists 2 do return none
    let domain := property.appFn!.appArg!
    if domain.containsFVar x.fvarId! then return none
    let some inst ← synthInstance? (← mkAppM ``Nonempty #[domain]) | return none
    let y ← mkAppM ``Classical.choice #[inst]
    let relation := property.appArg!
    let some (_, lhs, rhs) := (mkApp relation y).headBeta.eq? | return none
    let value := if lhs == x then rhs else lhs
    unless (lhs == x || rhs == x) && !value.containsFVar x.fvarId! do return none
    let proof ← mkAppOptM ``Exists.intro #[domain, relation.replaceFVar x value, y, ← mkEqRefl value]
    return some (← mkAppOptM ``Subtype.mk #[base, pred, value, proof])

/-- Recover a subtype element from a selected proof of its predicate or
of the corresponding existential. Inferring the element from the proof
also works when it was never exported as a separate constant. -/
private def subtypeEvidence? (type nonempty : Expr) (properties : Array Expr) :
    MetaM (Option Expr) := do
  let reduced ← whnfD type
  unless reduced.isAppOfArity ``Subtype 2 do return none
  let base := reduced.appFn!.appArg!
  let pred := reduced.appArg!
  let budget ← Export.SearchBudget.create 512
  return (← budget.run do
    if let some proof ← checkedEvidence? nonempty (do
        let some value ← rangeElement? base pred | return none
        return some (← mkAppM ``Nonempty.intro #[value])) then return some proof
    for proof in properties do
      let result ← checkedEvidence? nonempty <| withNewMCtxDepth do
        let statement ← inferType proof
        let (x, hx) ← if statement.isAppOfArity ``Exists 2 &&
            (← isDefEq statement (← mkAppM ``Exists #[pred])) then
            pure (← mkAppM ``Classical.choose #[proof], ← mkAppM ``Classical.choose_spec #[proof])
          else do
            let x ← mkFreshExprMVar base
            unless ← isDefEq (mkApp pred x).headBeta statement do return none
            pure (← instantiateMVars x, proof)
        if x.hasMVar then return none
        let value ← mkAppOptM ``Subtype.mk #[base, pred, x, hx]
        return some (← mkAppM ``Nonempty.intro #[value])
      if result.isSome then return result
    return none).join

private def oneEvidence? (type : Expr) (u level : Level) : MetaM (Option Expr) := do
  let .some inst ← trySynthInstance (mkApp (mkConst ``One [u]) type) | return none
  let value := mkApp2 (mkConst ``One.one [u]) type inst
  return some (mkApp2 (mkConst ``Nonempty.intro [level]) type value)

/-- Normalization can hide the spelling used to index instances for a
bundled carrier. Try the coerced types of local values occurring in the
subtype, accepting only a definitionally equal carrier and actual evidence.
`Nonempty` synthesis also uses registered `Inhabited` instances. Some
carriers (such as a subgroup) supply `One` without either instance. -/
private def carrierEvidence? (type nonempty : Expr) (level : Level) : MetaM (Option Expr) := do
  let reduced ← whnfD type
  unless reduced.isAppOfArity ``Subtype 2 do return none
  let budget ← Export.SearchBudget.create 256
  let result ← budget.run do
    let vars := collectFVars {} type
    let vars := if reduced == type then vars else collectFVars vars reduced
    let context ← getLCtx
    let mut attempts := 0
    for id in vars.fvarIds do
      if attempts >= 8 then break
      let some decl := context.find? id | continue
      if decl.type.isSort || (← isProp decl.type) then continue
      attempts := attempts + 1
      let result ← checkedEvidence? nonempty do
        let some carrier ← coerceToSort? decl.toExpr | return none
        let carrier ← instantiateMVars carrier
        if carrier == type || carrier.hasMVar || carrier.hasLooseBVars then return none
        unless ← isDefEq carrier type do return none
        if let some proof ← synthInstance? (mkApp (mkConst ``Nonempty [level]) carrier) then
          return some proof
        let some u := level.dec | return none
        oneEvidence? carrier u level
      if result.isSome then return result
    return none
  return result.getD none

/-- A constructor already specialized to the parameters of a small record. -/
private def recordCtor? (type : Expr) (limit : Nat) : MetaM (Option (Expr × Nat)) := do
  let .const name levels := type.getAppFn | return none
  let env ← getEnv
  unless (getStructureInfo? env name).isSome do return none
  let some (.inductInfo info) := env.find? name | return none
  let [ctor] := info.ctors | return none
  let some (.ctorInfo fields) := env.find? ctor | return none
  unless type.getAppNumArgs == fields.numParams && fields.numFields ≤ limit do return none
  return some (mkAppN (mkConst ctor levels) type.getAppArgs, fields.numFields)

/-- Some first-order sorts are small dictionaries. A visible value can
supply their data, even when there is no instance for the dictionary.
For an equality field, require a real subsingleton instance. The two
constructor levels also cover a record extending a one-field parent. -/
private def recordWitness? (type : Expr) (evidence : Inhabitants) (depth : Nat) :
    MetaM (Option Expr) := do
  let depth + 1 := depth | return none
  let some (ctor, count) ← recordCtor? type 2 | return none
  unless isClass (← getEnv) type.getAppFn.constName! do return none
  let mut value := ctor
  for _ in [:count] do
    let .forallE _ domain _ _ ← whnf (← inferType value) | return none
    if domain.isSort then return none
    let field? ← if ← isProp domain then
        forallBoundedTelescope domain (some 2) fun xs body => do
          let some (_, lhs, rhs) := body.eq? | return none
          let proof ← mkAppM ``Subsingleton.elim #[lhs, rhs]
          return some (← mkLambdaFVars xs proof)
      else do
        if let some x ← Export.Internal.localDomainWitness domain
            (evidence.hints ++ evidence.candidates) evidence.budget 0 then
          pure (some x)
        else recordWitness? domain evidence depth
    let some field := field? | return none
    value := mkApp value field
  return some value

/-- A function sort may be inhabited even when its codomain is empty.
Use an argument or a data projection of one, abstracted back over the
binders. In particular no element of the domain needs to exist. -/
private def functionWitness? (type : Expr) : MetaM (Option Expr) :=
  forallBoundedTelescope type (some 2) fun xs result => do
    let fields ← IO.mkRef 12
    for x in xs do
      let domain ← inferType x
      if ← isDefEq domain result then return some (← mkLambdaFVars xs x)
      if let some (ctor, 1) ← recordCtor? result 1 then
        if let .forallE _ required _ _ ← whnf (← inferType ctor) then
          if ← isDefEq domain required then return some (← mkLambdaFVars xs (mkApp ctor x))
      for value in ← Export.Internal.dataWitnessProjections x domain fields do
        if ← isDefEq (← inferType value) result then
          return some (← mkLambdaFVars xs value)
    return none

/-- For records of maps, try the fields of a visible record of the same
family, including their inverse laws. Otherwise require projections or
single-field constructors with laws holding by definitional equality. -/
private def mapRecordWitness? (type : Expr) (evidence : Inhabitants) : MetaM (Option Expr) := do
  let some (ctor, count) ← recordCtor? type 4 | return none
  let .forallE _ first _ _ ← whnf (← inferType ctor) | return none
  unless first.isForall && !(← isProp first) do return none
  let name := type.getAppFn.constName!
  let mut fields := #[]
  for e in evidence.hints ++ evidence.candidates do
    if fields.size ≥ 12 then break
    unless (← inferType e).isAppOf name do continue
    for field in getStructureFields (← getEnv) name do
      fields := fields.push (← mkProjection e field)
  let mut value := ctor
  for _ in [:count] do
    let .forallE _ domain _ _ ← whnf (← inferType value) | return none
    let field? ← fields.findM? fun x => do isDefEq (← inferType x) domain
    if let some field := field? then
      value := mkApp value field
    else if ← isProp domain then
      let some proof ← forallBoundedTelescope (← whnf domain) (some 2) fun xs body => do
        let some (_, lhs, rhs) := (← whnf body).eq? | return none
        unless ← isDefEq lhs rhs do return none
        return some (← mkLambdaFVars xs (← mkEqRefl lhs))
        | return none
      value := mkApp value proof
    else
      unless domain.isForall do return none
      let some field ← functionWitness? domain | return none
      value := mkApp value field
  return some value

/-- A `Nonempty τ` instance: by instance synthesis, from a hint, or from a
value the local context provides (possibly through local functions). -/
def inhabitant? (type : Expr) (evidence? : Option Inhabitants := none) :
    MetaM (Option Expr) := do
  let .sort level ← whnfD (← inferType type) | return none
  let nonempty := mkApp (mkConst ``Nonempty [level]) type
  if let some inst ← synthInstance? nonempty then return some inst
  -- A class such as `Invertible 1` is inhabited by its instance
  -- (`invertibleOne`), which no `Nonempty` instance reaches.
  if (← isClass? type).isSome then
    if let .some inst ← trySynthInstance type then
      return some (mkApp2 (mkConst ``Nonempty.intro [level]) type inst)
  if let some u := level.dec then
    if let some proof ← checkedEvidence? nonempty (oneEvidence? type u level) then return some proof
  if let some proof ← carrierEvidence? type nonempty level then
    trace[vampire.routes] "Lean recovered inhabitation evidence for the carrier {type}"
    return some proof
  let some evidence := evidence? | return none
  -- Each type gets the whole search budget: a type without evidence must not
  -- exhaust it for the next one.
  evidence.budget.set 64
  let intro (value : Expr) := mkApp2 (mkConst ``Nonempty.intro [level]) type value
  for value in evidence.hints do
    if ← isDefEq (← inferType value) type then return some (intro value)
  if let some value ← Export.Internal.localDomainWitness type evidence.candidates evidence.budget 3 then
    return some (intro value)
  if let some proof ← subtypeEvidence? type nonempty evidence.properties then return some proof
  if type.isForall then
    let budget ← Export.SearchBudget.create 256
    return (← budget.run (checkedEvidence? nonempty do
      return (← functionWitness? type).map intro)).getD none
  if (← isClass? type).isSome && !(← isProp type) then
    let budget ← Export.SearchBudget.create 256
    return (← budget.run (checkedEvidence? nonempty do
      return (← recordWitness? type evidence 2).map intro)).getD none
  if type.isApp && !(← isProp type) then
    let budget ← Export.SearchBudget.create 256
    return (← budget.run (checkedEvidence? nonempty do
      return (← mapRecordWitness? type evidence).map intro)).getD none
  return none

/-- A proof of a proposition used as a sort: `trivial`, or from the local
context or the problem's constants. -/
private partial def proofOf? (proposition : Expr) (evidence : Inhabitants) (depth : Nat := 2) :
    MetaM (Option Expr) := do
  if ← isDefEq proposition (mkConst ``True) then return some (mkConst ``trivial)
  evidence.budget.set 64
  if let some proof ← Export.Internal.localDomainWitness proposition evidence.candidates
      evidence.budget 3 then
    return some proof
  if depth == 0 then return none
  -- Unfolded (`s.Nonempty` is `∃ x, x ∈ s`): an existential from a candidate
  -- witness and a proof of its instance, a conjunction from its two parts.
  let unfolded ← whnfD proposition
  match unfolded.getAppFn, unfolded.getAppArgs with
  | .const ``Exists _, #[domain, body] =>
    for candidate in evidence.candidates do
      let saved ← saveState
      unless ← isDefEq (← inferType candidate) domain do
        saved.restore; continue
      if let some proof ← proofOf? (body.beta #[candidate]).headBeta evidence (depth - 1) then
        return some (← mkExpectedTypeHint (← mkAppM ``Exists.intro #[candidate, proof]) proposition)
      saved.restore
    return none
  | .const ``And _, #[left, right] =>
    let some l ← proofOf? left evidence (depth - 1) | return none
    let some r ← proofOf? right evidence (depth - 1) | return none
    return some (← mkExpectedTypeHint (← mkAppM ``And.intro #[l, r]) proposition)
  | _, _ =>
    if unfolded == proposition then return none
    proofOf? unfolded evidence (depth - 1)

/-- The nonempty type of a type `τ : Type u`: `α` when `τ` is `α.type`,
otherwise `⟨τ, h⟩ : NonemptyType.{u}` for an instance `h : Nonempty τ`. -/
private def toNonempty (τ : Expr) (evidence? : Option Inhabitants := none) : MetaM Expr := do
  if τ.isAppOfArity ``NonemptyType.type 1 then return τ.appArg!
  let some u ← universeOf? τ | throwError "IR replay: the proposition{indentExpr τ}\nis used as a type"
  let some inst ← inhabitant? τ evidence?
    | throwError "IR replay: no `Nonempty` instance or local value for the type{indentExpr τ}"
  let sort := mkSort (.succ u)
  let predicate := Expr.lam `α sort (mkApp (mkConst ``Nonempty [.succ u]) (.bvar 0)) .default
  return mkApp4 (mkConst ``Subtype.mk [.succ (.succ u)]) sort predicate τ inst

/-- A polymorphic sort constructor may have an `Inhabited` instance that
depends on `Inhabited` parameters. Its type parameters already carry proofs
of `Nonempty`; provide the corresponding dictionaries for instance search. -/
private def toNonemptySort (τ : Expr) (evidence : Inhabitants) (params : Array Expr) : MetaM Expr := do
  if params.isEmpty then return ← toNonempty τ evidence
  let saved ← saveState
  try toNonempty τ evidence
  catch _ =>
    saved.restore
    let rec withInstances (i : Nat) : MetaM Expr := do
      if h : i < params.size then
        let proof ← mkAppM ``Subtype.property #[params[i]]
        let instance_ ← mkAppM ``Classical.inhabited_of_nonempty #[proof]
        mapLetDeclZeta `inhabitedParam (← inferType instance_) instance_ fun _ =>
          withInstances (i + 1)
      else
        toNonempty τ evidence
    withInstances 0

/-- The local signature's conditional: `Bool.ite'`, which takes no
`Decidable` instance. The backend's FOOL handlers expect it, and it needs no
instance for the local, opaque condition. -/
private def localIte (α c a b : Expr) : MetaM Expr := do
  return mkApp4 (mkConst ``VampireHammer.Bool.ite' [← getLevel α]) α c a b

/-- Rewrite every conditional `@ite α c inst a b` in `e` to `ite' c a b`:
the normalized term and, if anything changed, a proof `e = normalized`. -/
private def iteToLocal (e : Expr) : MetaM (Expr × Option Expr) := do
  -- Abstract the constant `ite.{u}` and rewrite with `Bool.ite_simp` by
  -- `congrArg`, at each universe in turn. No unification is involved, so a
  -- conditional whose type and branches agree only up to unfolding
  -- (`@ite ℕ c h x (1 : Multiplicative ℕ)`) is rewritten too.
  let mut current := e
  let mut proof? : Option Expr := none
  for u in iteLevels e #[] do
    let ite := mkConst ``ite [u]
    let iteType ← inferType ite
    let motive ← withLocalDeclD `ite iteType fun f =>
      mkLambdaFVars #[f] (current.replace fun x => if x == ite then some f else none)
    -- `current = motive (fun α p _ => ite' p)`, beta-reduced.
    let step ← mkCongrArg motive (mkConst ``VampireHammer.Bool.ite_simp [u])
    let rewritten ← Core.betaReduce ((← inferType step).appArg!)
    let step ← mkExpectedTypeHint step (← mkEq current rewritten)
    proof? ← match proof? with
      | some p => some <$> mkEqTrans p step
      | none => pure (some step)
    current := rewritten
  pure (current, proof?)
where
  /-- The universe levels of the `ite` constants in `e`. -/
  iteLevels (e : Expr) (acc : Array Level) : Array Level :=
    match e with
    | .const ``ite [u] => if acc.contains u then acc else acc.push u
    | .app f a => iteLevels a (iteLevels f acc)
    | .lam _ d b _ | .forallE _ d b _ => iteLevels b (iteLevels d acc)
    | .letE _ t v b _ => iteLevels b (iteLevels v (iteLevels t acc))
    | .mdata _ b | .proj _ _ b => iteLevels b acc
    | _ => acc

/-- An instance-erased sort (`vampire.irEraseInstanceSorts`) is not a local
sort: its meaning depends on an instance, which each occurrence recovers (by
synthesis from the instances in scope, or by unification within its step).
It is interpreted at its real type, with the type arguments given, or, in a
monomorphic dialect, its ground ones. -/
private def erasedSort? (sig : Signature) (c : Nat) (args : List Ty) (argExprs : Array Expr) :
    MetaM (Option Expr) := do
  let some decl := sig.tycons[c]? | return none
  if decl.interp.erased == 0 then return none
  if argExprs.size == decl.arity then return some (← decl.interp.instantiate argExprs)
  some <$> Interpret.interpTy sig.resolver #[] (.con c args)

/-- Metavariables for the erased instances of the sort `decl` at the type
arguments `tyExprs`, typed by its `erasedTypes` under `r`. -/
private def erasedHoles (r : Resolver) (decl : TyConDecl) (tyExprs : Array Expr) :
    MetaM (Array Expr) := do
  let mut type ← Interpret.interpAnnotatedTy r tyExprs decl.erasedAnnotations
    (Ty.arrows decl.erasedTypes .prop)
  let mut holes := #[]
  for _ in [:decl.interp.erased] do
    let .forallE _ domain body _ := type
      | throwError "IR replay: the erased instances of {decl.name} have no sorts"
    let hole ← mkFreshExprMVar domain
    holes := holes.push hole
    type := body.instantiate1 hole
  return holes

/-- A rendered sort in the local signature. In polymorphic dialects the local
of an instance-erased sort takes its instances after its type arguments
(`withSorts`): the annotated ones (`Interpret.interpAnnotatedTy`), else
metavariables, which `solveHoles` assigns from the formula they occur in. -/
private partial def localTycon (sig : Signature) (tycons : Std.HashMap (Nat × List Ty) SortLocal)
    (polymorphic : Bool) (evidence? : Option Inhabitants)
    (const : Nat → List Ty → Array Expr → MetaM Expr)
    (c : Nat) (args : List Ty) (argExprs : Array Expr) : MetaM Expr := do
  if !polymorphic then
    if let some real ← erasedSort? sig c args argExprs then return real
  let key := if polymorphic then (c, []) else (c, args)
  let some entry := tycons[key]? | throwError "IR replay: sort {c} was not rendered"
  if !polymorphic then return entry.apply #[]
  let some decl := sig.tycons[c]? | throwError "IR replay: unknown sort {c}"
  let tyExprs := argExprs.extract 0 decl.arity
  let insts ← if decl.interp.erased == 0 || argExprs.size > decl.arity then
      pure (argExprs.extract decl.arity argExprs.size)
    else
      let r := { ite := localIte, const, tycon := localTycon sig tycons polymorphic evidence? const }
      -- A ground occurrence has the instances of every ground occurrence.
      if let some (some insts) := sig.groundInstances[(c, args)]? then
        insts.toArray.mapM (Interpret.interpTm r #[] #[])
      else erasedHoles r decl tyExprs
  return entry.apply ((← tyExprs.mapM (toNonempty · evidence?)) ++ insts)

/-- Assign the instances that interpretation left as metavariables
(`localTycon`) by type-checking `e`; Vampire's formulas do not record them. -/
private def solveHoles (e : Expr) : MetaM Expr := do
  if !e.hasExprMVar then return e
  check e
  let e ← instantiateMVars e
  if e.hasExprMVar then
    throwError "IR replay: the erased instances in{indentExpr e}\nare not determined"
  return e

private def Context.resolver (ctx : Context) (proofLocals : Std.HashMap Nat Expr)
    (flipped : Std.HashMap (Nat × List Ty) Expr := {}) : Resolver :=
  let const c tys tyExprs := do
    if let some local_ := proofLocals[c]? then
      return mkAppN local_ (← tyExprs.mapM (toNonempty · ctx.evidence?))
    let key := if ctx.polymorphic then (c, []) else (c, tys)
    let some local_ := flipped[key]? <|> ctx.consts[key]?
      | throwError "IR replay: constant {ctx.proof.sig.consts[c]?.map (·.name) |>.getD "?"} has no local"
    if ctx.polymorphic then return mkAppN local_ (← tyExprs.mapM (toNonempty · ctx.evidence?))
    return local_
  { ite := localIte, typeArgs := ctx.polymorphic, const,
    tycon := localTycon ctx.proof.sig ctx.tycons ctx.polymorphic ctx.evidence? const }

/-- Run `k` with local nonempty types `names[i] : NonemptyType`. -/
private def withNamedTypes (names : Array String) (k : Array Expr → MetaM α) : MetaM α :=
  go 0 #[]
where
  go (i : Nat) (acc : Array Expr) : MetaM α :=
    if h : i < names.size then
      withLocalDeclD (Name.mkSimple names[i]) nonemptyType fun α => go (i + 1) (acc.push α)
    else k acc
  termination_by names.size - i

/-- `withNamedTypes` with generated names. -/
private def withTypeParams (n : Nat) (k : Array Expr → MetaM α) : MetaM α :=
  withNamedTypes ((Array.range n).map (s!"T{·}")) k

/-- Rename the leading `∀` binders of `e`. -/
private def renameLeading : Expr → List String → Expr
  | .forallE _ d b bi, name :: rest => .forallE (Name.mkSimple name) d (renameLeading b rest) bi
  | e, _ => e

/-- Preserve the names that OldCNF uses below conjunctions and disjunctions. -/
private partial def renameCnfBinders (formula : Expr) (names : List String) :
    Expr × List String :=
  match formula, names with
  | .forallE _ domain body binderInfo, name :: rest =>
    let (body, rest) := renameCnfBinders body rest
    (.forallE (Name.mkSimple name) domain body binderInfo, rest)
  | .app (.app (.const op _) left) right, _ =>
    if op == ``And || op == ``Or then
      let (left, rest) := renameCnfBinders left names
      let (right, rest) := renameCnfBinders right rest
      (mkApp2 formula.getAppFn left right, rest)
    else (formula, names)
  | _, _ => (formula, names)

/-- Strip `n` leading universal quantifiers off an IR formula. -/
private def stripAll : Nat → Tm → Option Tm
  | 0, t => some t
  | n + 1, .app (.builtin .all _) (.lam _ body) => stripAll n body
  | _, _ => none

/-- Flatten a disjunction tree into its literals, dropping `$false`. -/
private partial def literals (t : Tm) : Array Tm :=
  match t.getAppFnArgs with
  | (.builtin .or _, #[a, b]) => literals a ++ literals b
  | (.builtin .false _, #[]) => #[]
  | _ => #[t]

/-- The Lean proposition of a split component that quantifies over types
(`Proof.Step.avatarComponent?`): `∀ ᾱ : NonemptyType, component`. -/
private def avatarComponentProp (r : Resolver) (step : Proof.Step) (component : Tm) : MetaM Expr :=
  withNamedTypes step.componentTyParams fun params => do
    let body ← solveHoles (← Interpret.interpTm r (params.map typeOf) #[] component)
    let names := step.componentTyParams.toList ++ step.componentBinders.toList.map (·.1)
    return renameLeading (← mkForallFVars params body) names

/-- The Lean statement of a step, and its clause literals in the clause phase.
Literals have loose bound variables for all leading binders, type parameters
included, like the target. -/
private def translateStep (r : Resolver) (step : Proof.Step) :
    MetaM (Expr × Option (Array Expr)) := do
  -- `spl ↔ ∀ ᾱ, component`: a singleton clause without binders.
  if let some component := step.avatarComponent? then
    let atom ← solveHoles (← Interpret.interpTm r #[] #[] step.formula)
    let target := mkIff atom (← avatarComponentProp r step component)
    return (target, if step.clausePhase then some #[target] else none)
  withNamedTypes step.tyParams fun params => do
    let αs := params.map typeOf
    let body ← Interpret.interpTm r αs #[] step.formula
    let holes := body.hasExprMVar
    let body ← solveHoles body
    let target ← mkForallFVars params body
    let names := step.tyParams.toList ++ step.binders.toList.map (·.1)
    let target := if step.nestedCnfBinders.isEmpty then renameLeading target names
      else (renameCnfBinders target (names ++ step.nestedCnfBinders.toList)).1
    if !step.clausePhase then return (target, none)
    let some inner := stripAll step.binders.size step.formula
      | throwError "IR replay: clause {step.name} lost its binders"
    -- With erased instances, the binder sorts are the solved ones of `body`.
    let rec openBinders (i : Nat) (rest : Expr) (xs : Array Expr) : MetaM (Array Expr) := do
      if h : i < step.binders.size then
        let (name, ty) := step.binders[i]
        let domain ← if holes then
            let .forallE _ domain _ _ := rest
              | throwError "IR replay: clause {step.name} lost its binders"
            pure domain
          else Interpret.interpTy r αs ty
        withLocalDeclD (Name.mkSimple name) domain fun x =>
          openBinders (i + 1) (if holes then rest.bindingBody!.instantiate1 x else rest) (xs.push x)
      else
        let opened ← (literals inner).mapM fun l => do solveHoles (← Interpret.interpTm r αs xs l)
        return opened.map (·.abstract (params ++ xs))
    return (target, some (← openBinders 0 body #[]))

/-- The `Backend.Step` handlers receive. -/
private def backendStep (step : Proof.Step) (factName? : Option String) : Backend.Step :=
  { name := step.name
    binders := (step.tyParams ++ step.binders.map (·.1)).map fun name => { name }
    existentialVariables := step.existentials
    componentBinders := (step.componentTyParams ++ step.componentBinders.map (·.1)).map fun name =>
      { name }
    parents := step.parents.map fun name => { name }
    sourceFact? := factName?
    inference? := step.inference?
    clausePhase := step.clausePhase }

private def isParentlessRule (inference : Inference) : Bool :=
  inference.avatarDefinition?.isSome || inference.predicateDefinition?.isSome ||
    inference.choiceAxiom?.isSome || inference.functionalExtensionality?.isSome ||
    inference.rule == "theory_tautology_sat_conflict" || isDatatypeRule inference.rule ||
    inference.rule == "fool_exhaustiveness_axiom" || inference.rule == "fool_distinctness_axiom"

/-- IR constants occurring in a term. -/
private partial def constsOf : Tm → Array Nat
  | .const c _ => #[c]
  | .app f a => constsOf f ++ constsOf a
  | .lam _ b => constsOf b
  | _ => #[]

private def collectParents (ctx : Context) (state : State) (step : Proof.Step) :
    MetaM (Array ParentProof) := do
  let needsCnf := step.inference?.any (·.rule == "cnf_transformation")
  step.parents.mapM fun name => do
    let some parent := state.replayed[name]?
      | throwError "IR replay: step {step.name} refers to unavailable parent {name}"
    let cnfCandidates : MetaM (Option (Array (Expr × Expr))) := do
      if !needsCnf then return none
      if let some cached := (← ctx.cnfCache.get)[name]? then return cached
      let prepared ← BackendPreprocessing.prepareCnf parent.proof
      ctx.cnfCache.modify (·.insert name prepared)
      return prepared
    return { parent := { name }, binders := parent.step.binders
             existentialVariables := parent.step.existentialVariables
             componentBinders := parent.step.componentBinders, target := parent.target, clauseForm := parent.clauseForm
             clauseLiterals? := parent.clauseLiterals?, cnfCandidates, proof := parent.proof }

/-- Reconstruct one step whose symbols are all bound. -/
private def replayNode (ctx : Context) (state : State) (step : Proof.Step) : MetaM State := do
  for c in constsOf step.formula do
    if c ≥ ctx.proof.sig.consts.size then throwError "IR replay: unknown constant {c}"
    if ctx.proof.symbols.any (·.const == c) && !state.proofLocals.contains c then
      let name := ctx.proof.sig.consts[c]!.name
      throwError "IR replay: step {step.name} uses the prover symbol {name}, \
        whose introduction (rule {step.inference?.map (·.rule) |>.getD "?"}) is not supported yet"
  let r := ctx.resolver state.proofLocals state.flipped
  let (target, clauseLiterals?) ← translateStep r step
  let parents ← collectParents ctx state step
  let sourceProof? ← match step.fact? with
    | some i => match ctx.facts[i]? with
      | some h => pure (some h)
      | none => throwError "IR replay: step {step.name} cites fact {i} without a local hypothesis"
    | none => pure none
  if parents.isEmpty && sourceProof?.isNone && !step.inference?.any isParentlessRule then
    throwError "IR replay: step {step.name} has neither a source fact nor parents"
  -- The SAT trail is a checked hint: the backend refutes the boundary
  -- clauses itself if it cannot replay the trail.
  let satProof? ← step.satTrail?.mapM fun trail => do
    let clauses ← trail.nodes.mapM fun node => do
      let literals ← (literals node.formula).mapM (Interpret.interpTm r #[] #[])
      return { name := node.name, literals, rule := node.rule
               parents := node.parents.map fun name => { name } : SatClause }
    return (trail.root, clauses)
  let datatypeRule := step.inference?.any (isDatatypeRule ·.rule)
  let hiddenLaws := if datatypeRule then #[] else ctx.laws.map (·.fvarId!)
  let input : RuleInput := {
    step := backendStep step (step.fact?.map toString), target, clauseLiterals?, parents, sourceProof?
    sourceFVars := ctx.facts.toArray.map (·.2.fvarId!) ++ hiddenLaws
    inhabitants := ctx.sortInhabitants
    symbols := state.symbols, satProof?, avatarAtoms? := some state.avatarAtoms
    datatypeLaws := if datatypeRule then ctx.laws else #[] }
  trace[vampire.replay] "IR replay {step.name}: {step.inference?.map (·.rule) |>.getD "input"}"
  -- Folded symbols stay folded; every other proof-local `let` (the AVATAR
  -- components) may be unfolded.
  let unfoldable : FVarIdSet := state.avatarAtoms.foldl
    (fun set atom => match atom.fvarId? with | some id => set.insert id | none => set) {}
  let proof ← if state.folded.isEmpty then Backend.reconstruct input else
    withConfig (fun c => { c with zetaDelta := false }) <|
      withZetaDeltaSet unfoldable (Backend.reconstruct input)
  let storesClause := Backend.storesClauseForm input
  let proof ← if storesClause || (← inferType proof) == target then pure proof
    else pure (mkExpectedPropHint proof target)
  let replayed := state.replayed.insert step.name
    { step := input.step, target, clauseForm := storesClause, clauseLiterals?, proof }
  let finalProof? := if step.formula == .builtin .false [] then some proof else state.finalProof?
  return { state with index := state.index + 1, replayed, finalProof? }

/-- Match the witness order to the certificate's bindings. -/
private def orderedBindings? (variables : Array String) (info : SkolemizationInfo) :
    Option (Array SkolemBinding) := do
  guard (variables.size == info.bindings.size)
  guard (variables.toList.eraseDups.length == variables.size)
  variables.mapM fun v => info.bindings.find? (·.existentialVariable == v)

/-- The Lean type Vampire's declaration gives a prover symbol in the local
signature, for cross-checking an inferred value. -/
private def declaredType (ctx : Context) (proofLocals : Std.HashMap Nat Expr) (decl : ConstDecl) :
    MetaM Expr :=
  withTypeParams decl.tyParams fun params => do
    mkForallFVars params (← Interpret.interpTy (ctx.resolver proofLocals) (params.map typeOf) decl.type)

/-- The binder levels (outermost `0`) of the arguments of the first
application of constant `c` to bound variables in `t`, under `depth` binders. -/
private partial def skolemArgLevels? (c : Nat) (t : Tm) (depth : Nat := 0) : Option (Array Nat) :=
  let (head, args) := t.getAppFnArgs
  let direct : Option (Array Nat) := match head with
    | .const c' _ =>
      if c' != c then none else
      args.mapM fun
        | .bvar i => if i < depth then some (depth - 1 - i) else none
        | _ => none
    | _ => none
  match direct with
  | some levels => some levels
  | none =>
    let inHead := match head with
      | .lam _ body => skolemArgLevels? c body (depth + 1)
      | _ => none
    inHead <|> args.findSome? (skolemArgLevels? c · depth)

/-- The witness `value : ∀ x₀ … xₙ₋₁, τ` over the enclosing universals in
outermost-first order, re-abstracted in the order in which the step's
formula applies the Skolem symbol. Vampire's higher-order output can apply
`sK1 @ X1 @ X0` while its certificate reads `sK1(X0,X1)`. -/
private def permuteSkolemArgs (value : Expr) (levels : Array Nat) : MetaM Expr := do
  let sorted := levels.qsort (· < ·)
  unless sorted.toList.eraseDups.length == levels.size && sorted != levels do return value
  -- Formula argument `j` is the original argument at rank `rank j`.
  let rank (j : Nat) : Nat := sorted.idxOf levels[j]!
  forallBoundedTelescope (← inferType value) levels.size fun xs _ => do
    unless xs.size == levels.size do return value
    -- New binder `j` stands for original argument `rank j`.
    let order := (Array.range levels.size).map rank
    let ys ← order.mapIdxM fun _ r => pure xs[r]!
    -- An argument whose sort depends on a later one (an erased instance,
    -- `vampire.irEraseInstanceSorts`) has no such order.
    for h : j in [:ys.size] do
      let type ← instantiateMVars (← inferType ys[j])
      if type.hasAnyFVar fun y => (ys.extract (j + 1) ys.size).contains (.fvar y) then
        throwError "IR replay: the Skolem function's argument {ys[j]} depends on a later argument"
    mkLambdaFVars ys (mkAppN value xs)

/-- Bind the Skolem functions of one `skolemize` step, in witness order. -/
private partial def withSkolemLets (ctx : Context) (bindings : Array SkolemBinding) (i : Nat)
    (values : Array Expr) (state : State) (k : State → MetaM Expr) (formula? : Option Tm := none) :
    MetaM Expr := do
  let some binding := bindings[i]? | k state
  let some symbol := ctx.proof.symbols.find? (·.name == binding.symbol)
    | throwError "IR replay: Skolem {binding.symbol} is not declared in the proof"
  let some value := values[i]?
    | throwError "IR replay: no existential witness left for Skolem {binding.symbol}"
  let value ← match formula? >>= skolemArgLevels? symbol.const with
    | some levels => permuteSkolemArgs value levels
    | none => pure value
  -- The witness fixes the Skolem function's type: its arguments are the
  -- enclosing universal variables and its codomain the existential's type.
  let type ← instantiateMVars (← inferType value)
  let declared ← declaredType ctx state.proofLocals ctx.proof.sig.consts[symbol.const]!
  unless ← isDefEq type declared do
    throwError "IR replay: Skolem {binding.symbol} has type {type}, but Vampire declares {declared}"
  trace[vampire.replay] "IR Skolem let {binding.symbol} : {type}"
  withLetDecl (Name.mkSimple binding.symbol) type value fun x =>
    withSkolemLets ctx bindings (i + 1) values
      { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert binding.symbol x
                   folded := state.folded.insert x.fvarId! } k formula?

/-! ### Named formulas -/

private def looseBVarRange : Tm → Nat
  | .bvar i => i + 1
  | .app f a => max (looseBVarRange f) (looseBVarRange a)
  | .lam _ b => looseBVarRange b - 1
  | _ => 0

private def binary? (b : Builtin) (t : Tm) : Option (Tm × Tm) :=
  match t.getAppFnArgs with
  | (.builtin b' _, #[x, y]) => if b' == b then some (x, y) else none
  | _ => none

private def negated? : Tm → Option Tm
  | .app (.builtin .not _) a => some a
  | _ => none

private def mkNotTm (t : Tm) : Tm := .app (.builtin .not []) t

private def isApplicationOf (c : Nat) (t : Tm) : Bool :=
  match t.getAppFnArgs.1 with
  | .const c' _ => c' == c
  | _ => false

/-- `sP(x̄)` from `$true = sP(x̄)` or `sP(x̄) = $true`. -/
private def trueEquation? (c : Nat) (t : Tm) : Option Tm := do
  let (l, r) ← binary? .eq t
  if l == .builtin .true [] && isApplicationOf c r then return r
  if r == .builtin .true [] && isApplicationOf c l then return l
  none

/-- Re-express `t`, which lives under `depth` binders of a definition branch,
over the defined symbol's arguments: the branch variable `args[i]` becomes
`bvar (n - 1 - i)` (with `depth` added under nested binders). Fails if `t`
mentions another branch variable. -/
private def overArguments (args : Array Nat) (depth : Nat) : Tm → Option Tm
  | .bvar i =>
    if i < depth then some (.bvar i) else do
      let position ← args.findIdx? (· == i - depth)
      some (.bvar (depth + args.size - 1 - position))
  | .app f a => .app <$> overArguments args depth f <*> overArguments args depth a
  | .lam ty b => .lam ty <$> overArguments args (depth + 1) b
  | t => some t

/-- One branch `∀ x̄, condition ⇒ sym(x̄) = value` (or `⇔` for a
proposition) of a FOOL conditional definition: the condition, the value, and
the symbol's type arguments, over the symbol's arguments. -/
private partial def conditionalBranch? (c : Nat) (branch : Tm) : Option (Tm × Tm × List Ty × Nat) := do
  let rec strip : Tm → Tm
    | .app (.builtin .all _) (.lam _ body) => strip body
    | t => t
  let (condition, equation) ← binary? .imp (strip branch)
  let (l, r) ← binary? .eq equation <|> binary? .iff equation
  let (app, value) ← if isApplicationOf c l then some (l, r)
    else if isApplicationOf c r then some (r, l) else none
  let (.const _ tys, args) := app.getAppFnArgs | none
  let args ← args.mapM fun | .bvar i => some i | _ => none
  guard (args.toList.eraseDups.length == args.size)
  return (← overArguments args 0 condition, ← overArguments args 0 value, tys, args.size)

/-- Read a definition body as `(sP(x̄), φ)`, meaning that `sP(x̄) := φ` makes
it hold. The shapes are those the inference handlers expect:
* `φ ∨ ¬ sP(x̄)`, with the literal anywhere among the disjuncts, and the
  positive spelling `ψ ∨ sP(x̄)`, which names `¬ ψ` (formula naming, general
  splitting);
* `sP(x̄) ↔ φ` in either orientation, possibly with a negated side
  (`φ ↔ ¬ sP(x̄)` names `¬ φ`), as in equality proxies;
* `sF(x̄) = t` in either orientation (function definitions). -/
private def definitionShape? (c : Nat) (body : Tm) : Option (Tm × Tm) := do
  if let some (l, r) := binary? .iff body then
    if isApplicationOf c l then return (l, r)
    if isApplicationOf c r then return (r, l)
    -- FOOL formula naming: `φ ⇔ ($true = bG(x̄))`.
    if let some app := trueEquation? c r then return (app, l)
    if let some app := trueEquation? c l then return (app, r)
    if let some inner := negated? r then
      if isApplicationOf c inner then return (inner, mkNotTm l)
    if let some inner := negated? l then
      if isApplicationOf c inner then return (inner, mkNotTm r)
    none
  if let some (l, r) := binary? .eq body then
    if isApplicationOf c l then return (l, r)
    if isApplicationOf c r then return (r, l)
    none
  -- A literal `sP(x̄)`, or in higher-order output `sP(x̄) = $true`.
  let atom? (l : Tm) : Option Tm :=
    if isApplicationOf c l then some l else trueEquation? c l
  let lits := literals body
  let i ← lits.findIdx? fun l => (atom? l).isSome || ((negated? l).bind atom?).isSome
  let others := lits.eraseIdx! i
  let rest := if h : others.size > 0 then
      (others.pop.foldr (fun l acc => Tm.mkAppN (.builtin .or []) #[l, acc]) others.back)
    else .builtin .false []
  match (negated? lits[i]!).bind atom? with
  | some inner => return (inner, rest)
  | none => return ((atom? lits[i]!).get!, mkNotTm rest)

/-- The Lean value that a definition step gives its symbol `c`: the named
formula abstracted over the symbol's type and term arguments. The arguments
must be distinct variables of the definition, and the named formula may
mention no other variable, so the value is closed. -/
private partial def definitionValue (ctx : Context) (state : State) (step : Proof.Step) (c : Nat)
    (symbolName : String) : MetaM Expr := do
  let r := ctx.resolver state.proofLocals state.flipped
  let some body := stripAll step.binders.size step.formula
    | throwError "IR replay: definition {step.name} lost its binders"
  withNamedTypes step.tyParams fun params => do
    let αs := params.map typeOf
    let rec openBinders (i : Nat) (xs : Array Expr) : MetaM Expr := do
      if h : i < step.binders.size then
        let (name, ty) := step.binders[i]
        return ← withLocalDeclD (Name.mkSimple name) (← Interpret.interpTy r αs ty) fun x =>
          openBinders (i + 1) (xs.push x)
      let variables := params ++ xs
      let closed (value : Expr) : MetaM Expr := do
        if value.hasAnyFVar (fun f => variables.any (·.fvarId! == f)) then
          throwError "IR replay: definition {step.name} names a formula with variables \
            that are not arguments of {symbolName}"
        return value
      let typeArgs (tys : List Ty) : MetaM (Array Expr) := do
        let args ← tys.toArray.mapM fun
          | .var i => match params[i]? with
            | some p => pure p
            | none => throwError "IR replay: definition {step.name} has an unbound type variable"
          | _ => throwError "IR replay: {symbolName} is applied to a non-variable type in {step.name}"
        unless args.toList.eraseDups.length == args.size do
          throwError "IR replay: {symbolName} repeats a type argument in {step.name}"
        return args
      -- FOOL conditional: `(∀ x̄, ¬c ⇒ sym(x̄) = r) ∧ (∀ x̄, c ⇒ sym(x̄) = l)`
      -- names `fun x̄ => ite c l r`.
      if step.inference?.any (·.rule == "fool_ite_definition") then
        let some (first, second) := binary? .and body
          | throwError "IR replay: conditional definition {step.name} is not a conjunction"
        let (some (c₁, v₁, tys, n), some (c₂, v₂, tys₂, n₂)) :=
            (conditionalBranch? c first, conditionalBranch? c second)
          | throwError "IR replay: conditional definition {step.name} has an unsupported branch"
        unless tys == tys₂ && n == n₂ do
          throwError "IR replay: the branches of {step.name} define {symbolName} differently"
        let (condition, positive, negative) ←
          if c₂ == mkNotTm c₁ then pure (c₁, v₁, v₂)
          else if c₁ == mkNotTm c₂ then pure (c₂, v₂, v₁)
          else throwError "IR replay: the branch conditions of {step.name} are not complementary"
        let some decl := ctx.proof.sig.consts[c]? | throwError "IR replay: unknown constant {c}"
        let (domains, result) := (decl.type.subst tys.toArray).unArrows
        unless domains.length == n do
          throwError "IR replay: {symbolName} is not fully applied in {step.name}"
        let valueTm := domains.foldr Tm.lam
          (Tm.mkAppN (.builtin .ite [result]) #[condition, positive, negative])
        let tyArgs ← typeArgs tys
        return ← closed (← mkLambdaFVars tyArgs (← Interpret.interpTm r αs xs valueTm))
      -- Inequality splitting: `¬ sP(t)` for a ground `t` names `· ≠ t`.
      if let some inner := negated? body then
        if isApplicationOf c inner then
          if let (.const _ tys, #[t]) := inner.getAppFnArgs then
            if looseBVarRange t == 0 then
              let tyArgs ← typeArgs tys
              let e ← Interpret.interpTm r αs xs t
              let value ← withLocalDeclD `x (← inferType e) fun x => do
                mkLambdaFVars (tyArgs.push x) (mkNot (← mkEq x e))
              return ← closed value
      let some (app, named) := definitionShape? c body
        | throwError "IR replay: definition {step.name} of {symbolName} has no supported shape \
            (`∀ x̄, φ ∨ ¬ {symbolName}(x̄)`, `↔`, `=`, or `¬ {symbolName}(t)`)"
      let (.const _ tys, args) := app.getAppFnArgs
        | throwError "IR replay: internal error: definition head is not {symbolName}"
      let tyArgs ← typeArgs tys
      let termArgs ← args.mapM fun
        | .bvar i => match xs[xs.size - 1 - i]? with
          | some x => pure x
          | none => throwError "IR replay: loose variable in definition {step.name}"
        | _ => throwError "IR replay: {symbolName} has a non-variable argument in {step.name}"
      unless termArgs.toList.eraseDups.length == termArgs.size do
        throwError "IR replay: {symbolName} repeats an argument in {step.name}"
      closed (← mkLambdaFVars (tyArgs ++ termArgs) (← Interpret.interpTm r αs xs named))
    openBinders 0 #[]

/-- Bind the symbol a definition step introduces to the formula it names.
Like Skolem functions, the symbol stays folded for ordinary rules; the
definition and folding handlers unfold it. -/
private def withDefinitionLet (ctx : Context) (state : State) (step : Proof.Step)
    (symbolName : String) (k : State → MetaM Expr) : MetaM Expr := do
  let some symbol := ctx.proof.symbols.find? (·.name == symbolName)
    | throwError "IR replay: defined symbol {symbolName} is not declared in the proof"
  let value ← definitionValue ctx state step symbol.const symbolName
  let type ← instantiateMVars (← inferType value)
  let declared ← declaredType ctx state.proofLocals ctx.proof.sig.consts[symbol.const]!
  unless ← isDefEq type declared do
    throwError "IR replay: {symbolName} names a formula of type {type}, but Vampire declares {declared}"
  trace[vampire.replay] "IR definition let {symbolName} : {type} := {value}"
  withLetDecl (Name.mkSimple symbolName) type value fun x =>
    k { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert symbolName x
                   folded := state.folded.insert x.fvarId! }

/-- Bind an AVATAR split atom to its component at its `avatar_definition`
step `spl ↔ component`. Unlike named formulas, ordinary rules may unfold it. -/
private def withAvatarLet (ctx : Context) (state : State) (step : Proof.Step)
    (symbolName : String) (k : State → MetaM Expr) : MetaM Expr := do
  let some symbol := ctx.proof.symbols.find? (·.name == symbolName)
    | throwError "IR replay: AVATAR atom {symbolName} is not declared in the proof"
  unless step.tyParams.isEmpty && step.binders.isEmpty do
    throwError "IR replay: AVATAR definition {step.name} has binders"
  let value ← match step.avatarComponent? with
    | some component =>
      avatarComponentProp (ctx.resolver state.proofLocals state.flipped) step component
    | none => definitionValue ctx state step symbol.const symbolName
  unless ← isProp value do
    throwError "IR replay: AVATAR component of {symbolName} is not a proposition"
  trace[vampire.replay] "IR AVATAR let {symbolName} := {value}"
  withLetDecl (Name.mkSimple symbolName) (mkSort .zero) value fun x =>
    k { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert symbolName x
                   avatarAtoms := state.avatarAtoms.push x }

/-! ### Difference witnesses -/

/-- `Nonempty α`: by instance synthesis, or the property of an IR sort
`T.type` with `T : NonemptyType`. -/
private def nonemptyInstance (α : Expr) : MetaM Expr := do
  if let some inst ← synthInstance? (← mkAppM ``Nonempty #[α]) then return inst
  match (← whnfR α).getAppFnArgs with
  | (``Subtype.val, #[_, _, T]) | (``NonemptyType.type, #[T]) =>
    mkExpectedTypeHint (← mkAppM ``Subtype.property #[T]) (← mkAppM ``Nonempty #[α])
  | _ => throwError "IR replay: no inhabitant of {α} for a difference witness"

/-- Bind the witness of a `negative_extensionality` step. For a parent literal
`f ≠ g` it is `differenceWitness f g`, abstracted over the parent variables
it depends on, so that `f sK ≠ g sK`. The value does not depend on the parent
proof. -/
private def withDifferenceWitnessLet (ctx : Context) (state : State) (step : Proof.Step)
    (info : Backend.NegativeExtensionalityInfo) (k : State → MetaM Expr) : MetaM Expr := do
  let some symbol := ctx.proof.symbols.find? (·.name == info.symbol)
    | throwError "IR replay: difference witness {info.symbol} is not declared in the proof"
  let some parent := (step.parents[0]? >>= state.replayed.get?)
    | throwError "IR replay: difference witness {info.symbol} has an unavailable parent"
  let scope := parent.step.binders.map (·.name)
  let some dependencies := Backend.witnessDependencyIndices? scope info.dependencies
    | throwError "IR replay: difference witness {info.symbol} has incorrect dependencies"
  let some literals := parent.clauseLiterals?
    | throwError "IR replay: difference witness {info.symbol} requires a clause parent"
  let some selected := literals[info.literal.index]?
    | throwError "IR replay: difference witness literal index is out of range"
  let value ← forallBoundedTelescope parent.target (some scope.size) fun args _ => do
    unless args.size == scope.size do throwError "IR replay: difference witness binder count mismatch"
    let selected ← Core.betaReduce (selected.instantiateRev args)
    let some equation := selected.not? | throwError "IR replay: difference witness requires a disequality"
    let some (_, left, right) := equation.eq?
      | throwError "IR replay: difference witness requires equality operands"
    let .forallE _ domain range _ ← whnf (← inferType left)
      | throwError "IR replay: difference witness requires function operands"
    if range.hasLooseBVars then throwError "IR replay: dependent extensionality is unsupported"
    -- Without other evidence, a parent that is the disequality itself shows
    -- the domain nonempty (`Backend.nonempty_of_ne_functions`).
    let inst ← try nonemptyInstance domain catch error => do
      unless literals.size == 1 && scope.isEmpty do throw error
      let some proof ← (do
          let disequality ← mkAppM ``Ne #[left, right]
          if ← isDefEq (← inferType parent.proof) disequality then
            return some (← mkExpectedTypeHint parent.proof disequality)
          else return none)
        | throw error
      mkAppM ``Backend.nonempty_of_ne_functions #[proof]
    let value ← mkAppOptM ``Backend.differenceWitness #[domain, range, inst, left, right]
    let type ← inferType value
    for (argument, index) in args.zipIdx do
      if !dependencies.contains index &&
          (value.containsFVar argument.fvarId! || type.containsFVar argument.fvarId!) then
        throwError "IR replay: difference witness {info.symbol} omits a dependency"
    mkLambdaFVars (dependencies.map (args[·]!)) value
  let type ← instantiateMVars (← inferType value)
  let declared ← declaredType ctx state.proofLocals ctx.proof.sig.consts[symbol.const]!
  unless ← isDefEq type declared do
    throwError "IR replay: difference witness {info.symbol} has type {type}, but Vampire declares {declared}"
  trace[vampire.replay] "IR difference witness let {info.symbol} : {type} := {value}"
  withLetDecl (Name.mkSimple info.symbol) type value fun x =>
    k { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert info.symbol x
                   folded := state.folded.insert x.fvarId! }

/-! ### Higher-order operators and witnesses -/

/-- Bind a fresh prover symbol to `value`, checked against Vampire's declared
type, and continue in its scope. -/
private def withOperatorLet (ctx : Context) (state : State) (symbolName : String) (what : String)
    (value? : Expr → MetaM (Option Expr)) (k : State → MetaM Expr) : MetaM Expr := do
  let some symbol := ctx.proof.symbols.find? (·.name == symbolName)
    | throwError "IR replay: {what} {symbolName} is not declared in the proof"
  let type ← declaredType ctx state.proofLocals ctx.proof.sig.consts[symbol.const]!
  let some value ← value? type
    | throwError "IR replay: {what} {symbolName} has an unsupported type {type}"
  trace[vampire.replay] "IR {what} let {symbolName} : {type} := {value}"
  withLetDecl (Name.mkSimple symbolName) type value fun x =>
    k { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert symbolName x
                   folded := state.folded.insert x.fvarId! }

/-- Bind a quantifier witness: for a parent literal `∃ x, P x` (or `¬ ∀ x, P x`)
it is `quantifierWitness P`, abstracted over the parent variables it depends
on, or over the printed dependency terms of a reused witness. The value does
not depend on the parent proof. -/
private def withQuantifierWitnessLet (ctx : Context) (state : State)
    (info : Backend.QuantifierWitnessInfo) (k : State → MetaM Expr) : MetaM Expr := do
  let some symbol := ctx.proof.symbols.find? (·.name == info.symbol)
    | throwError "IR replay: quantifier witness {info.symbol} is not declared in the proof"
  let some parent := state.replayed[info.literal.parent]?
    | throwError "IR replay: quantifier witness {info.symbol} has an unavailable parent"
  let names := parent.step.binders.map (·.name)
  let some dependencies := Backend.witnessDependencyIndices? names info.dependencies
    | throwError "IR replay: quantifier witness {info.symbol} has incorrect dependencies"
  let some literals := parent.clauseLiterals?
    | throwError "IR replay: quantifier witness {info.symbol} requires a clause parent"
  let some selected := literals[info.literal.index]?
    | throwError "IR replay: quantifier witness literal index is out of range"
  let value ← forallBoundedTelescope parent.target (some names.size) fun args _ => do
    unless args.size == names.size do throwError "IR replay: quantifier witness binder count mismatch"
    let selected ← Core.betaReduce (selected.instantiateRev args)
    let some (_, predicate) ← Backend.higherOrderExistentialCondition selected
      | throwError "IR replay: quantifier witness requires an existential or negated universal"
    let witness ← mkAppM ``Backend.quantifierWitness #[predicate]
    let witnessType ← inferType witness
    if info.dependencyTerms.isEmpty then
      for (argument, index) in args.zipIdx do
        if !dependencies.contains index &&
            (witness.containsFVar argument.fvarId! || witnessType.containsFVar argument.fvarId!) then
          throwError "IR replay: quantifier witness {info.symbol} omits a dependency"
      return ← mkLambdaFVars (dependencies.map (args[·]!)) witness
    -- A reused witness prints its dependencies as terms: generalize each.
    let mut terms := #[]
    for raw in info.dependencyTerms do
      let some term ← Backend.Internal.materializeMetadataTerm raw state.symbols (names.zip args)
        | throwError "IR replay: quantifier witness {info.symbol} has an invalid dependency term"
      terms := terms.push term
    let rec generalize (i : Nat) (body : Expr) (fvars : Array Expr) : MetaM Expr := do
      if h : i < terms.size then
        withLocalDeclD (Name.mkSimple s!"dependency{i}") (← inferType terms[i]) fun fresh => do
          let abstracted ← kabstract body terms[i]
          generalize (i + 1) (abstracted.instantiate1 fresh) (fvars.push fresh)
      else
        for argument in args do
          if body.containsFVar argument.fvarId! then
            throwError "IR replay: quantifier witness dependency terms do not cover {argument}"
        mkLambdaFVars fvars body
    generalize 0 witness #[]
  let type ← instantiateMVars (← inferType value)
  let declared ← declaredType ctx state.proofLocals ctx.proof.sig.consts[symbol.const]!
  unless ← isDefEq type declared do
    throwError "IR replay: quantifier witness {info.symbol} has type {type}, but Vampire declares {declared}"
  trace[vampire.replay] "IR quantifier witness let {info.symbol} : {type} := {value}"
  withLetDecl (Name.mkSimple info.symbol) type value fun x =>
    k { state with proofLocals := state.proofLocals.insert symbol.const x
                   symbols := state.symbols.insert info.symbol x
                   folded := state.folded.insert x.fvarId! }

/-! ### Polarity flipping -/

/-- A literal's sign and atom. -/
private def literalSign : Tm → Bool × Tm
  | .app (.builtin .not _) atom => (false, atom)
  | atom => (true, atom)

/-- Vampire's `consistent_polarity_flipping` replaces selected predicates `p`
by `¬p` throughout the clausified problem but keeps printing `p`; the proof is
printed in creation order, so every step from the first flipping step on reads
a flipped `p` as `¬p`. The flipped predicates are read off the flipping steps:
a literal that changes sign marks its head. Literals are paired by atom, since
either clause may be reordered. -/
def polarityFlips (proof : DecodedProof) (polymorphic : Bool) :
    Except String (Option (String × Array (Nat × List Ty))) := do
  let byName := proof.steps.foldl (fun m step => m.insert step.name step)
    ({} : Std.HashMap String Proof.Step)
  let mut boundary? : Option String := none
  let mut heads : Array (Nat × List Ty) := #[]
  for step in proof.steps do
    unless step.inference?.any (·.rule == "consistent_polarity_flipping") do continue
    if boundary?.isNone then boundary? := some step.name
    let #[parentName] := step.parents
      | throw s!"polarity flipping {step.name} does not have exactly one parent"
    let some parent := byName[parentName]?
      | throw s!"polarity flipping {step.name} refers to unknown parent {parentName}"
    let (some before, some after) := (stripAll parent.binders.size parent.formula,
        stripAll step.binders.size step.formula)
      | throw s!"polarity flipping {step.name} or its parent lost its binders"
    let mut unpaired := (literals before).toList
    for flippedLiteral in literals after do
      let (sign, atom) := literalSign flippedLiteral
      let some i := unpaired.findIdx? fun l => (literalSign l).2 == atom
        | throw s!"polarity flipping {step.name} changes a literal's atom"
      let (originalSign, _) := literalSign unpaired[i]!
      unpaired := unpaired.eraseIdx i
      if originalSign != sign then
        let .const c tys := atom.getAppFnArgs.1
          | throw s!"polarity flipping {step.name} flips a literal without a constant head"
        let key := if polymorphic then (c, []) else (c, tys)
        unless heads.contains key do heads := heads.push key
  return boundary?.map (·, heads)

/-- Bind `p_flipped := fun x̄ => ¬ p x̄` for every flipped predicate and let it
stand for `p` (and its TPTP name) from here on. Like named predicates, the
`let`s stay folded for ordinary rules. -/
private partial def withFlipLets (ctx : Context) (heads : List (Nat × List Ty)) (state : State)
    (k : State → MetaM Expr) : MetaM Expr := do
  match heads with
  | [] => k state
  | key :: rest =>
    -- A problem symbol, or a prover symbol bound earlier in the proof (such
    -- as a naming predicate).
    let proverSymbol := state.proofLocals[key.1]?
    let some original := proverSymbol <|> ctx.consts[key]?
      | throwError "IR replay: flipped predicate {key.1} has no local"
    let type ← inferType original
    let value ← forallTelescope type fun xs body => do
      unless body.isProp || (← isProp body) do
        throwError "IR replay: polarity-flipped symbol {original} is not a predicate"
      mkLambdaFVars xs (mkNot (mkAppN original xs))
    let name? := state.symbols.fold (init := none) fun found name v =>
      found <|> if v == original then some name else none
    let name := name?.getD s!"flipped{key.1}"
    trace[vampire.replay] "IR polarity flipping: {name} now denotes {value}"
    withLetDecl (Name.mkSimple s!"{name}_flipped") type value fun x =>
      withFlipLets ctx rest { state with
        flipped := state.flipped.insert key x
        proofLocals := if proverSymbol.isSome then state.proofLocals.insert key.1 x else state.proofLocals
        symbols := if name?.isSome then state.symbols.insert name x else state.symbols
        folded := state.folded.insert x.fvarId! } k

/-- Bind the prover symbols a step introduces and continue inside their scope. -/
private def introduceSymbols? (ctx : Context) (state : State) (step : Proof.Step)
    (resume : State → MetaM Expr) : MetaM (Option Expr) := do
  if let some (boundary, heads) := ctx.flips then
    if boundary == step.name && state.flipped.isEmpty && !heads.isEmpty then
      return some (← withFlipLets ctx heads.toList state resume)
  if let some info := step.inference? >>= (·.avatarDefinition?) then
    unless state.symbols.contains info.symbol do
      return some (← withAvatarLet ctx state step info.symbol resume)
  if let some info := step.inference? >>= (·.predicateDefinition?) then
    unless state.symbols.contains info.symbol do
      return some (← withDefinitionLet ctx state step info.symbol resume)
  if let some info := step.inference? >>= (·.quantifierWitness?) then
    unless state.symbols.contains info.symbol do
      unless info.introduce do
        throwError "IR replay: quantifier witness step {step.name} reuses unbound {info.symbol}"
      return some (← withQuantifierWitnessLet ctx state info resume)
  if let some info := step.inference? >>= (·.choiceAxiom?) then
    if info.introduce && !state.symbols.contains info.symbol then
      return some (← withOperatorLet ctx state info.symbol "choice operator"
        Backend.higherOrderChoiceValue resume)
  if let some info := step.inference? >>= (·.functionalExtensionality?) then
    if info.introduce && !state.symbols.contains info.symbol then
      return some (← withOperatorLet ctx state info.symbol "difference operator"
        Backend.higherOrderDifferenceValue resume)
  if let some info := step.inference? >>= (·.negativeExtensionality?) then
    unless state.symbols.contains info.symbol do
      return some (← withDifferenceWitnessLet ctx state step info resume)
  if let some info := step.inference? >>= (·.newCnfSkolemization?) then
    if info.introduced.all state.symbols.contains then return none
    unless info.bindings.all (!state.symbols.contains ·.symbol) && step.parents.size == 1 do
      throwError "IR replay: NewCNF Skolemization {step.name} has partially bound symbols or several parents"
    let some parent := state.replayed[step.parents[0]!]?
      | throwError "IR replay: NewCNF Skolemization {step.name} has an unavailable parent"
    if parent.clauseForm then
      throwError "IR replay: NewCNF Skolemization {step.name} has a clause parent"
    let parentProof ← mkExpectedTypeHint parent.proof parent.target
    let some result ← BackendSkolemization.skolemize parentProof parent.step.existentialVariables
      | throwError "IR replay: NewCNF Skolemization {step.name} could not prenex its parent after epsilon selection failed{indentExpr parent.target}"
    let some bindings := orderedBindings? result.variables { bindings := info.bindings }
      | throwError "IR replay: NewCNF Skolemization {step.name} does not match the witness order {result.variables}"
    return some (← withSkolemLets ctx bindings 0 result.values state resume)
  let some info := step.inference? >>= (·.skolemization?) | return none
  let unbound := info.bindings.filter (!state.symbols.contains ·.symbol)
  if unbound.isEmpty then return none
  unless unbound.size == info.bindings.size && step.parents.size == 1 do
    throwError "IR replay: Skolemization {step.name} has partially bound symbols or several parents"
  let some parent := state.replayed[step.parents[0]!]?
    | throwError "IR replay: Skolemization {step.name} has an unavailable parent"
  let parentProof ← if parent.clauseForm then pure parent.proof
    else mkExpectedTypeHint parent.proof parent.target
  let some result ← BackendSkolemization.skolemize parentProof parent.step.existentialVariables
    | throwError "IR replay: Skolemization {step.name} could not prenex its parent after epsilon selection failed{indentExpr parent.target}\nover {parent.step.existentialVariables}"
  let some bindings := orderedBindings? result.variables info
    | throwError "IR replay: Skolemization {step.name} does not match the witness order {result.variables}"
  return some (← withSkolemLets ctx bindings 0 result.values state resume step.formula)

private partial def replayFrom (ctx : Context) (state : State) : MetaM Expr := do
  let mut state := state
  while h : state.index < ctx.proof.steps.size do
    let step := ctx.proof.steps[state.index]
    if let some proof ← introduceSymbols? ctx state step (replayFrom ctx) then return proof
    state ← replayNode ctx state step
  let some finalProof := state.finalProof?
    | throwError "IR replay: the proof has no $false step"
  unless ← isDefEq (← inferType finalProof) (mkConst ``False) do
    throwError "IR replay: the $false step did not produce a proof of False"
  let lets := (← getLCtx).foldl (init := #[]) fun lets decl =>
    if decl.isLet then lets.push decl.toExpr else lets
  mkLetFVars lets finalProof

/-! ## The local signature -/

/-- A local with its real value. -/
private structure Boundary where
  locals : Array Expr := #[]
  values : Array Expr := #[]

private partial def Ty.tyconIds : Ty → Array Nat
  | .con c args => args.foldl (fun acc a => acc ++ Ty.tyconIds a) #[c]
  | .arrow d c => Ty.tyconIds d ++ Ty.tyconIds c
  | _ => #[]

/-- The rendered sorts and, in polymorphic dialects, the sorts that the
instances of erased sorts and the symbols of `symbols` need without being
rendered (`Semiring(R)` of `Module(R, M)`). -/
private partial def sortClosure (sig : Signature) (output : Output)
    (symbols : Array (String × Nat × List Ty)) : Array (String × Nat × List Ty) := Id.run do
  if !output.dialect.polymorphic || !sig.tycons.any (·.interp.erased > 0) then return output.sorts
  let mut sorts := output.sorts
  let mut queue := symbols.flatMap fun (_, c, _) => Ty.tyconIds sig.consts[c]!.type
  queue := queue ++ sorts.flatMap fun (_, c, _) => sig.tycons[c]!.erasedTypes.toArray.flatMap Ty.tyconIds
  while h : 0 < queue.size do
    let c := queue[0]
    queue := queue.extract 1 queue.size
    if sorts.any (·.2.1 == c) then continue
    let decl := sig.tycons[c]!
    sorts := sorts.push (s!"vampireSort_{decl.name}", c, [])
    queue := queue ++ decl.erasedTypes.toArray.flatMap Ty.tyconIds
  return sorts

/-- The rendered sorts in the order `withSorts` introduces them: an
instance-erased sort after the sorts of its instances. -/
private def sortOrder (sig : Signature) (sorts : Array (String × Nat × List Ty)) :
    Array (String × Nat × List Ty) := Id.run do
  let erased (c : Nat) := sig.tycons[c]!.interp.erased > 0
  let mut done := sorts.filter (!erased ·.2.1)
  let mut pending := sorts.filter (erased ·.2.1)
  while !pending.isEmpty do
    let ready (entry : String × Nat × List Ty) :=
      (sig.tycons[entry.2.1]!.erasedTypes.toArray.flatMap Ty.tyconIds).all fun d =>
        !erased d || done.any (·.2.1 == d)
    let next := pending.filter ready
    -- A cycle (or an unrendered sort) fails in `withSorts` instead.
    if next.isEmpty then return done ++ pending
    done := done ++ next
    pending := pending.filter (!ready ·)
  return done

/-- Introduce the rendered sorts as nonempty types. In polymorphic dialects a
type constructor of arity `n` is a local of type
`NonemptyType → … → NonemptyType`. -/
private partial def withSorts (problem : Problem) (output : Output) (evidence : Inhabitants)
    (sorts : Array (String × Nat × List Ty)) (i : Nat)
    (tycons : Std.HashMap (Nat × List Ty) SortLocal) (b : Boundary)
    (k : Std.HashMap (Nat × List Ty) SortLocal → Boundary → MetaM α) : MetaM α := do
  let withSorts := fun (i : Nat) => withSorts problem output evidence sorts i
  let some (name, c, args) := sorts[i]? | k tycons b
  let real := problem.sig.resolver
  let decl := problem.sig.tycons[c]!
  if decl.interp.erased > 0 then
    -- Instance-erased sorts stay real types in monomorphic dialects
    -- (`erasedSort?`).
    if !output.dialect.polymorphic then return ← withSorts (i + 1) tycons b k
    -- `MulAction : (G A : NonemptyType) → Monoid G → Type`, over the local
    -- sorts of its instances, which `sortOrder` introduces first.
    let noConst := fun _ _ _ => throwError "IR replay: internal error: constant in a sort"
    let local_ : Resolver := { ite := localIte, const := noConst,
                               tycon := localTycon problem.sig tycons true (some evidence) noConst }
    let instTypes (r : Resolver) (params : Array Expr) : MetaM Expr :=
      Interpret.interpAnnotatedTy r (params.map typeOf) decl.erasedAnnotations
        (Ty.arrows decl.erasedTypes .prop)
    -- Nonempty when every instance makes it so (`Subgroup G` has `⊥`), as
    -- a type argument must be.
    let (type, value, nonempty, level) ← withTypeParams decl.arity fun params => do
      let (value, sort, nonempty, level) ← forallBoundedTelescope (← instTypes real params)
          decl.interp.erased fun insts _ => do
        let applied ← real.tycon c [] (params.map typeOf ++ insts)
        try
          let value ← toNonemptySort applied evidence params
          let some u ← universeOf? applied | throwError "not a type"
          return (← mkLambdaFVars (params ++ insts) value, mkConst ``NonemptyType [u], true, u)
        catch error =>
          trace[vampire.replay] "IR replay: sort {name} ({applied}) is not known to be nonempty: {error.toMessageData}"
          return (← mkLambdaFVars (params ++ insts) applied, ← inferType applied, false, Level.zero)
      let type ← forallBoundedTelescope (← instTypes local_ params) decl.interp.erased
        fun insts _ => mkForallFVars (params ++ insts) sort
      return (type, value, nonempty, level)
    return ← withLocalDeclD (Name.mkSimple name) type fun x =>
      withSorts (i + 1) (tycons.insert (c, args) { local_ := x, nonempty, level })
        { locals := b.locals.push x, values := b.values.push value } k
  let arity := if output.dialect.polymorphic then problem.sig.tycons[c]!.arity else 0
  let (type, value, nonempty, level) ← withTypeParams arity fun params => do
    let applied ← if output.dialect.polymorphic then real.tycon c [] (params.map typeOf)
      else Interpret.interpTy real #[] (.con c args)
    try
      let value ← toNonemptySort applied evidence params
      let some u ← universeOf? applied | throwError "not a type"
      return (← mkForallFVars params (mkConst ``NonemptyType [u]), ← mkLambdaFVars params value,
        true, u)
    catch error =>
      trace[vampire.replay] "IR replay: sort {name} ({applied}) is not known to be nonempty: {error.toMessageData}"
      let sort ← inferType applied
      return (← mkForallFVars params sort, ← mkLambdaFVars params applied, false, Level.zero)
  withLocalDeclD (Name.mkSimple name) type fun x => do
    let tycons := tycons.insert (c, args) { local_ := x, nonempty, level }
    let b := { locals := b.locals.push x, values := b.values.push value }
    -- An element of a ground sort, for the handlers that must instantiate an
    -- erased variable (`vampireInhabitant*`): any
    -- element of a nonempty sort, or a proof of a proposition used as a sort.
    let element? ← if arity != 0 then pure none
      else if nonempty then
        let property ← mkAppM ``Subtype.property #[value]
        pure (some (mkApp (mkConst ``NonemptyType.type [level]) x, ← mkAppM ``Classical.choice #[property]))
      else if ← isProp value then
        pure ((← proofOf? value evidence).map (x, ·))
      else pure none
    -- A sort in `Sort u` (no `NonemptyType`) that replay can show inhabited
    -- gets a local `Nonempty` instance, for the handlers that lift
    -- existentials out of disjunctions (Skolemization) or pick an element.
    if element?.isNone && arity == 0 && !(← isProp value) then
      if let some inst ← inhabitant? value evidence then
        let instType ← mkAppM ``Nonempty #[x]
        let element ← mkAppM ``Classical.choice #[inst]
        return ← withLocalDeclD (Name.mkSimple s!"vampireNonempty_{name}") instType fun h =>
          withLocalDeclD (Name.mkSimple s!"vampireInhabitant_{name}") x fun y =>
            withSorts (i + 1) tycons
              { locals := b.locals ++ #[h, y], values := b.values ++ #[inst, element] } k
    let some (elementType, element) := element?
      | withSorts (i + 1) tycons b k
    withLocalDeclD (Name.mkSimple s!"vampireInhabitant_{name}") elementType fun y =>
      withSorts (i + 1) tycons
        { locals := b.locals.push y, values := b.values.push element } k

/-- Introduce the rendered symbols, typed over the local sorts. -/
private partial def withSymbols (problem : Problem) (output : Output)
    (sorts : (Nat → List Ty → Array Expr → MetaM Expr) → Resolver)
    (symbols : Array (String × Nat × List Ty))
    (i : Nat) (consts : Std.HashMap (Nat × List Ty) Expr) (names : Std.HashMap String Expr)
    (b : Boundary)
    (k : Std.HashMap (Nat × List Ty) Expr → Std.HashMap String Expr → Boundary → MetaM α) :
    MetaM α := do
  let some (name, c, tys) := symbols[i]? | k consts names b
  let decl := problem.sig.consts[c]!
  let real := problem.sig.resolver
  let k' := if output.dialect.polymorphic then decl.tyParams else 0
  let schema := if output.dialect.polymorphic then decl.type else decl.type.subst tys.toArray
  -- The instances of erased sorts are terms over the earlier symbols.
  let local_ : Resolver := sorts fun (c : Nat) (_ : List Ty) (tyExprs : Array Expr) => do
    let some x := consts.get? (c, ([] : List Ty))
      | throwError "IR replay: constant {problem.sig.consts[c]!.name} is not yet in scope"
    let args ← tyExprs.mapM fun τ => toNonempty τ
    return (mkAppN x args : Expr)
  let type ← withTypeParams k' fun params => do
    let ty ← if output.dialect.polymorphic then
        Interpret.interpAnnotatedTy local_ (params.map typeOf) decl.annotations schema
      else Interpret.interpTy local_ (params.map typeOf) schema
    mkForallFVars params ty
  let value ← withTypeParams k' fun params => do
    let tyExprs ← if output.dialect.polymorphic then pure (params.map typeOf)
      else tys.toArray.mapM (Interpret.interpTy real #[])
    mkLambdaFVars params (← real.const c tys tyExprs)
  withLocalDeclD (Name.mkSimple name) type fun x =>
    withSymbols problem output sorts symbols (i + 1) (consts.insert (c, tys) x) (names.insert name x)
      { locals := b.locals.push x, values := b.values.push value } k

/-- The sort applications in a type, for `Signature.groundInstances`. -/
private partial def groundOccurrences : Ty → Array (Nat × List Ty)
  | .con c args => args.foldl (fun acc a => acc ++ groundOccurrences a) #[(c, args)]
  | .arrow d c => groundOccurrences d ++ groundOccurrences c
  | _ => #[]

/-- The rendered symbols in the order `withSymbols` introduces them: in
polymorphic dialects, the constants that the instances of a symbol's erased
sorts mention before it, rendered or not. -/
private partial def symbolOrder (sig : Signature) (output : Output) :
    Array (String × Nat × List Ty) := Id.run do
  if !output.dialect.polymorphic then return output.symbols
  let mut done : Array (String × Nat × List Ty) := #[]
  for entry in output.symbols do
    done := visit done entry
  return done
where
  visit (done : Array (String × Nat × List Ty)) (entry : String × Nat × List Ty) :
      Array (String × Nat × List Ty) := Id.run do
    if done.any (·.2.1 == entry.2.1) then return done
    let mut done := done
    let decl := sig.consts[entry.2.1]!
    let ground := (groundOccurrences decl.type).filterMap fun key =>
      match sig.groundInstances[key]? with
      | some (some insts) => some insts
      | _ => none
    for insts in decl.annotations.map (·.2) ++ ground do
      for t in insts do
        for d in constsOf t do
          if d == entry.2.1 then continue
          let rendered := output.symbols.find? (·.2.1 == d)
          done := visit done (rendered.getD (s!"vampireInstance_{sig.consts[d]!.name}", d, []))
    return done.push entry

/-- Introduce local hypotheses for the used facts. -/
private partial def withFacts (problem : Problem) (local_ : Resolver) (used : Array Nat) (i : Nat)
    (facts : Std.HashMap Nat Expr) (hyps : Array (Nat × Expr))
    (k : Std.HashMap Nat Expr → Array (Nat × Expr) → MetaM α) : MetaM α := do
  let some index := used[i]? | k facts hyps
  let fact := problem.facts[index]!
  let statement ← withNamedTypes (fact.tyParams.map (·.1.toString)) fun params => do
    mkForallFVars params (← solveHoles (← Interpret.interpTm local_ (params.map typeOf) #[] fact.body))
  withLocalDeclD (Name.mkSimple s!"fact{index}") statement fun h =>
    withFacts problem local_ used (i + 1) (facts.insert index h) (hyps.push (index, h)) k

/-- A proof of `expected` from a fact's own proof. `expected` quantifies the
fact's type parameters over nonempty types; they are passed to the proof as
their underlying types. Universe parameters of the proof that are not
`fixedLevels` are instantiated to match. -/
private def factProof (fact : Fact) (expected : Expr) (fixedLevels : List Name) : MetaM Expr := do
  let some proof := fact.proof?
    | throwError "IR replay: fact {fact.name} has no proof"
  let type ← instantiateMVars (← inferType proof)
  let params := ((collectLevelParams {} proof).params ++ (collectLevelParams {} type).params)
    |>.toList.eraseDups.filter (!fixedLevels.contains ·)
  let mvars ← params.mapM fun _ => mkFreshLevelMVar
  let proof := proof.instantiateLevelParams params mvars
  let type := type.instantiateLevelParams params mvars
  let result ← forallBoundedTelescope expected fact.tyParams.size fun αs body => do
    let args := αs.map typeOf
    -- Determine the levels from the type parameters' sorts: the statements
    -- may be equal by reduction without unifying them (`(a, b).1 = a`).
    let mut applied := type
    for arg in args do
      let .forallE _ domain body _ ← whnf applied
        | throwError "IR replay: {fact.name} has fewer than {args.size} type parameters"
      let actual ← inferType arg
      unless ← isDefEq domain actual do
        throwError "IR replay: universe mismatch for {fact.name}: {arg} has sort {actual}, expected {← instantiateMVars domain}"
      applied := body.instantiate1 arg
    let proof := mkAppN proof args
    if ← isDefEq applied body then return ← mkLambdaFVars αs proof
    -- The local statement uses `ite'` where the source has `ite` with its
    -- instance. Normalize both sides (atoms may still contain `ite`) and
    -- transport.
    let (applied', appliedEq?) ← iteToLocal applied
    let (body', bodyEq?) ← iteToLocal body
    unless ← isDefEq applied' body' do
      throwError "IR replay: the statement of {fact.name}{indentExpr type}\ndoes not instantiate to{indentExpr expected}\n\
        (type parameters must be usable at `Type`)"
    let proof ← match appliedEq? with
      | some eq => mkEqMP eq proof
      | none => pure proof
    let proof ← match bodyEq? with
      | some eq => mkEqMPR eq proof
      | none => pure proof
    mkLambdaFVars αs proof
  let result ← instantiateMVars result
  if result.hasLevelMVar then
    throwError "IR replay: the universe levels of {fact.name} are not determined"
  return result

/-- The meanings of the problem's rendered symbols without type variables
(ground instances in monomorphic dialects, such as `@Prod.mk (α → β) Nat`):
closed terms of their types, so evidence that those types are nonempty
(`theBox : Box` for the sort `Box`), also through functions. -/
private def signatureCandidates (problem : Problem) (output : Output) : MetaM (Array Expr) := do
  let mut candidates := #[]
  for (_, c, tys) in output.symbols do
    let some decl := problem.sig.consts[c]? | continue
    -- Universe parameters are inferred from the type arguments.
    unless decl.interp.isSome && tys.length == decl.tyParams do continue
    try
      let value ← Interpret.interpTm problem.sig.resolver #[] #[] (.const c tys)
      unless value.hasLooseBVars || value.hasMVar do candidates := candidates.push value
    catch _ => pure ()
  return candidates

/-- Inhabitation evidence for a problem's sorts: hints, the local context and
the problem's own constants. -/
private def problemEvidence (problem : Problem) (output : Output) (inhabitants : Array Expr) :
    MetaM Inhabitants := do
  let properties := problem.facts.filterMap fun fact =>
    if fact.role == .axiom && fact.tyParams.isEmpty then fact.proof? else none
  return { hints := inhabitants, properties, budget := ← IO.mkRef 64
           candidates := (← Export.Internal.localWitnessCandidates) ++
             (← signatureCandidates problem output) }

def withOnlyProofLocals (problem : Problem) (inhabitants : Array Expr) (action : MetaM α) :
    MetaM α := do
  unless vampire.onlyFacts.get (← getOptions) do return ← action
  let roots := inhabitants ++ problem.facts.flatMap (fun fact => #[fact.statement] ++ fact.proof?.toArray)
  withErasedFVars (← Export.Internal.onlyExcludedProofs roots (keepNonemptyInstances := true)) action

/-- The ground sorts of a rendered problem whose real types replay cannot show
to be nonempty (no instance, hint or local evidence). A proof that needs
their inhabitants declines; the frontend can then assume them nonempty and
discharge the empty case separately (`EmptyDomains`). -/
def missingSorts (problem : Problem) (output : Output) (inhabitants : Array Expr := #[]) :
    MetaM (Array Expr) := withOnlyProofLocals problem inhabitants do
  let evidence ← problemEvidence problem output inhabitants
  let mut missing := #[]
  for (_, c, args) in output.sorts do
    let some decl := problem.sig.tycons[c]? | continue
    if output.dialect.polymorphic && decl.arity > 0 then continue
    let real ← Interpret.interpTy problem.sig.resolver #[] (.con c args)
    -- Only propositions are skipped: `ι : Sort u` has no `universeOf?` but
    -- can be empty (`iInf` over `ι`).
    let .sort level ← whnfD (← inferType real) | continue
    if (← isLevelDefEq level .zero) then continue
    if real.hasLooseBVars || real.hasMVar then continue
    if (← inhabitant? real evidence).isNone && !(← missing.anyM (isDefEq · real)) then
      trace[vampire.routes] "No Lean witness found for {real}. This domain may be empty."
      missing := missing.push real
  return missing

/-- Only retry under a Nonempty assumption when emptiness is also unknown.
This also covers concrete sorts introduced by grounding after normalization. -/
def assumptionCandidates (problem : Problem) (output : Output) (inhabitants : Array Expr := #[]) :
    MetaM (Array Expr) := do
  let missing ← missingSorts problem output inhabitants
  if missing.isEmpty then return #[]
  withOnlyProofLocals problem inhabitants do
    let budget ← Export.SearchBudget.create 400
    missing.filterM fun type => do
      let empty? ← budget.run <| withoutModifyingState do
        return (← EmptyDomains.searchEmpty? type).isSome
      return !empty?.getD false

/-- The datatype laws to bind: in polymorphic dialects the law facts, in
monomorphic ones their instances at the rendered ground instances of the
sorts. Only laws whose statements the local signature can express are kept. -/
private def lawFacts (problem : Problem) (output : Output) (local_ : Resolver) : MetaM (Array Fact) := do
  let laws := problem.facts.filter (·.role == .law)
  if laws.isEmpty then return #[]
  let candidates ← if output.dialect.polymorphic then pure laws else do
    let mut result := #[]
    for law in laws do
      if law.tyParams.isEmpty then result := result.push law; continue
      let mut seen : Array (List Ty) := #[]
      for (_, _, args) in output.sorts do
        unless args.length == law.tyParams.size && !seen.contains args do continue
        seen := seen.push args
        let some proof := law.proof? | continue
        let realArgs ← try args.toArray.mapM (Interpret.interpTy problem.sig.resolver #[] ·)
          catch _ => continue
        result := result.push { law with
          tyParams := #[], body := law.body.substTy args.toArray, proof? := some (mkAppN proof realArgs) }
    pure result
  candidates.filterM fun law => do
    try
      discard <| withNamedTypes (law.tyParams.map (·.1.toString)) fun params =>
        Interpret.interpTm local_ (params.map typeOf) #[] law.body
      return true
    catch _ => return false

/-- Introduce local hypotheses for the datatype laws. -/
private partial def withLaws (local_ : Resolver) (laws : Array Fact) (i : Nat) (hyps : Array Expr)
    (k : Array Expr → MetaM α) : MetaM α := do
  let some law := laws[i]? | k hyps
  let statement ← withNamedTypes (law.tyParams.map (·.1.toString)) fun params => do
    mkForallFVars params (← Interpret.interpTm local_ (params.map typeOf) #[] law.body)
  withLocalDeclD (Name.mkSimple s!"law{i}") statement fun h =>
    withLaws local_ laws (i + 1) (hyps.push h) k

/-- Replay a decoded proof of `problem` (rendered as `output`) to a proof of
`False` in the current local context. The facts used must carry proofs;
`fixedLevels` are the universe parameters of the current declaration. -/
def replay (problem : Problem) (output : Output) (proof : DecodedProof)
    (fixedLevels : List Name := []) (inhabitants : Array Expr := #[]) : MetaM Expr :=
  withOnlyProofLocals problem inhabitants do
  let cited := (proof.steps.filterMap (·.fact?)).toList.eraseDups.toArray
  -- A choice instance for an input symbol (`--choice_reasoning`) uses that
  -- symbol's defining fact, which Vampire deletes without citing it: bind
  -- every fact that has a proof then.
  let choiceOfInput := proof.steps.any fun step =>
    (step.inference? >>= (·.choiceAxiom?)).any (!·.introduce)
  let used := if choiceOfInput then
      cited ++ ((List.range problem.facts.size).toArray.filter fun i =>
        !cited.contains i && problem.facts[i]!.proof?.isSome && problem.facts[i]!.role != .law)
    else cited
  let cnfCache ← IO.mkRef {}
  let evidence ← problemEvidence problem output inhabitants
  let symbols := symbolOrder problem.sig output
  let sorts := sortOrder problem.sig (sortClosure problem.sig output symbols)
  withSorts problem output evidence sorts 0 {} {} fun tycons sortBoundary => do
    let polymorphic := output.dialect.polymorphic
    let sortResolver (const : Nat → List Ty → Array Expr → MetaM Expr) : Resolver := {
      ite := localIte
      typeArgs := polymorphic
      tycon := localTycon problem.sig tycons polymorphic (some evidence) const
      const }
    withSymbols problem output sortResolver symbols 0 {} {} {}
        fun consts names symbolBoundary => do
      do
        let flips ← match polarityFlips proof polymorphic with
          | .ok flips => pure flips
          | .error e => throwError "IR replay: {e}"
        let evidence? := if polymorphic then
            some { evidence with
              candidates := consts.fold (fun acc _ v => acc.push v) #[] ++ sortBoundary.locals }
          else none
        let sortInhabitants ← sortBoundary.locals.filterM fun x => do
          return (← x.fvarId!.getDecl).userName.toString.startsWith "vampireInhabitant_"
        let base : Context := { proof, polymorphic, tycons, consts, facts := {}, cnfCache, flips,
                                evidence?, sortInhabitants }
        let local_ := base.resolver {}
        -- Sort names by their entries: the sort boundary also holds the
        -- sorts' `vampireInhabitant_*` elements, so it does not line up with
        -- `output.sorts`.
        let symbols := output.sorts.foldl (init := names) fun m (n, c, args) =>
          let key := if polymorphic then (c, []) else (c, args)
          match tycons[key]? with
          | some entry => m.insert n entry.local_
          | none => m
        -- FOOL's Boolean constants, as certificate terms such as `b(X0,$false)`.
        let symbols := (symbols.insert "$true" (mkConst ``True)).insert "$false" (mkConst ``False)
        let laws ← if proof.steps.any (·.inference?.any (isDatatypeRule ·.rule)) then
            lawFacts problem output local_ else pure #[]
        withFacts problem local_ used 0 {} #[] fun facts hyps => withLaws local_ laws 0 #[] fun lawHyps => do
          let ctx := { base with facts, laws := lawHyps }
          let body ← replayFrom ctx { symbols }
          let locals := sortBoundary.locals ++ symbolBoundary.locals
          let values := sortBoundary.values ++ symbolBoundary.values
          let expectedOf (h : Expr) : MetaM Expr := do
            Core.betaReduce ((← inferType h).replaceFVars locals values |>.headBeta)
          let mut factProofs := #[]
          for (index, h) in hyps do
            factProofs := factProofs.push (← factProof problem.facts[index]! (← expectedOf h) fixedLevels)
          for (law, h) in laws.zip lawHyps do
            factProofs := factProofs.push (← factProof law (← expectedOf h) fixedLevels)
          let closed ← mkLambdaFVars (locals ++ hyps.map (·.2) ++ lawHyps) body
          let marker := if output.dialect.higherOrder then
            ``VampireHammer.Replay.higherOrderRefutation else ``VampireHammer.Replay.firstOrderRefutation
          return mkApp (mkConst marker) (mkAppN closed (values ++ factProofs))

end Replay

end VampireHammer.IR
