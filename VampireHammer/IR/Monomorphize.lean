import VampireHammer.IR.Interpret
import VampireHammer.IR.Check
import VampireHammer.IR.Proof.Decode

/-!
# Ground instances of polymorphic facts

TF1/TH1 proof steps are polymorphic over all of `$tType` at once. Lean's types
are stratified into universes, and replay instantiates type parameters as
`NonemptyType.{0}`. A problem whose sorts are not all in `Type` (a Mathlib
theorem about `G : Type u`, which also mentions `ℕ` through `nsmul`) therefore
cannot be replayed polymorphically. Such a problem is made ground: every
polymorphic fact is replaced by its instances at the ground types it meets,
and the problem is rendered in TF0/TH0, where every sort is its own local of
its own universe.

Instances are found by matching: the type arguments of the fact's polymorphic
occurrences (constants, built-ins, binder types) against the ground
occurrences of the same constants and type constructors in the other facts,
one pattern after the other. New ground facts can enable further matches, so
this is iterated a few rounds. The fact's Lean statement and proof are
instantiated at the corresponding Lean types, with its universe parameters
re-inferred.
-/

namespace VampireHammer.IR

open Lean Meta

namespace Monomorphize

/-- Match a type pattern (with type variables) against a ground type,
extending the substitution `σ` (indexed by type variable). -/
partial def matchTy (σ : Array (Option Ty)) : Ty → Ty → Option (Array (Option Ty))
  | .var i, t => match σ[i]? with
    | some (some s) => if s == t then some σ else none
    | some none => some (σ.set! i (some t))
    | none => none
  | .prop, .prop => some σ
  | .con c args, .con c' args' =>
    if c != c' || args.length != args'.length then none
    else (args.zip args').foldlM (fun σ (a, b) => matchTy σ a b) σ
  | .arrow d c, .arrow d' c' => do matchTy (← matchTy σ d d') c c'
  | _, _ => none

/-- An occurrence to match: a constant (or built-in) with its type arguments,
or a type. -/
inductive Occurrence where
  | const (c : Nat) (tys : List Ty)
  | builtin (b : Builtin) (tys : List Ty)
  | type (ty : Ty)
  deriving BEq, Hashable

partial def occurrences : Tm → Array Occurrence
  | .const c tys => #[.const c tys]
  | .builtin b tys => if tys.isEmpty then #[] else #[.builtin b tys]
  | .app f a => occurrences f ++ occurrences a
  | .lam ty b => #[.type ty] ++ occurrences b
  | _ => #[]

def Occurrence.hasVar : Occurrence → Bool
  | .const _ tys | .builtin _ tys => tys.any Ty.hasVar
  | .type ty => ty.hasVar

/-- A pattern that is only a type variable (a binder of type `T0`, or `=` at
`T0`) matches every ground type, including class types, and only produces
junk instances (`SemilatticeSup (SemilatticeSup α)`). -/
private def Occurrence.informative : Occurrence → Bool
  | .type (.var _) => false
  | .builtin _ tys => !tys.all (· matches .var _)
  | _ => true

/-- Subterm types of a type, so that `List T0` also meets the ground `List ℕ`
occurring inside `Option (List ℕ)`. -/
partial def groundSubtypes : Ty → List Ty
  | t@(.con _ args) => t :: args.flatMap groundSubtypes
  | t@(.arrow d c) => t :: groundSubtypes d ++ groundSubtypes c
  | t => [t]

private partial def subTypes : Ty → Array Ty
  | t@(.con _ args) => args.foldl (fun acc a => acc ++ subTypes a) #[t]
  | t@(.arrow d c) => #[t] ++ subTypes d ++ subTypes c
  | t => #[t]

private def matchOccurrence (σ : Array (Option Ty)) (pattern ground : Occurrence) :
    Option (Array (Option Ty)) :=
  let matchArgs (tys tys' : List Ty) :=
    if tys.length != tys'.length then none
    else (tys.zip tys').foldlM (fun σ (a, b) => matchTy σ a b) σ
  match pattern, ground with
  | .const c tys, .const c' tys' => if c != c' then none else matchArgs tys tys'
  | .builtin b tys, .builtin b' tys' => if b != b' then none else matchArgs tys tys'
  | .type t, .type t' => matchTy σ t t'
  | _, _ => none

/-- Complete substitutions for `n` type variables, combining matches of the
patterns one after the other (each matched or skipped). -/
partial def substitutions (n : Nat) (patterns ground : Array Occurrence) (limit : Nat) :
    Array (Array Ty) := Id.run do
  let mut found : Array (Array Ty) := #[]
  let mut stack : List (Nat × Array (Option Ty)) := [(0, Array.replicate n none)]
  let mut budget := 2000
  while !stack.isEmpty && found.size < limit && budget > 0 do
    let (i, σ) :: rest := stack | break
    stack := rest
    budget := budget - 1
    if σ.all Option.isSome then
      let tys := σ.map (·.get!)
      unless found.contains tys do found := found.push tys
      continue
    let some pattern := patterns[i]? | continue
    stack := (i + 1, σ) :: stack
    for g in ground do
      if let some σ' := matchOccurrence σ pattern g then
        if σ' != σ then stack := (i + 1, σ') :: stack
  return found

end Monomorphize

open Monomorphize in
/-- Instantiate a polymorphic fact at ground types. -/
private def Fact.instantiate (sig : Signature) (fact : Fact) (tys : Array Ty) (fixedLevels : List Name) :
    MetaM (Option Fact) := do
  let types ← tys.mapM (Interpret.interpTy sig.resolver #[])
  let params := (collectLevelParams {} fact.statement).params.toList.filter (!fixedLevels.contains ·)
  let mvars ← params.mapM fun _ => mkFreshLevelMVar
  let mut statement := fact.statement.instantiateLevelParams params mvars
  for type in types do
    let .forallE _ domain body _ ← whnf statement | return none
    -- Use one set of level metavariables for the entire application.
    -- Matching the first type can constrain the universe of the next.
    let actual ← inferType type
    unless ← isDefEq domain actual do
      trace[vampire.routes] "universe mismatch for candidate {fact.name} at {types}: {type} has sort {actual}, expected {← instantiateMVars domain}"
      return none
    statement := body.instantiate1 type
  let levels ← mvars.mapM fun l => do
    let l ← instantiateLevelMVars l
    return if l.hasMVar then Level.zero else l
  let instantiated ← instantiateMVars (statement.instantiateLevelParams params levels)
  let instantiated := instantiated.replaceLevel fun
    | .mvar _ => some .zero
    | _ => none
  let proof? := fact.proof?.map fun proof =>
    mkAppN (proof.instantiateLevelParams params levels) types
  return some { fact with tyParams := #[], body := fact.body.substTy tys, statement := instantiated, proof? }

/-- Try one common closed, inhabited sort already present in the problem.
This is used for a schematic TF1 certificate with no explicit ground
instantiation. The resulting premises still need an independent refutation. -/
def Problem.closedUnaryInstance? (problem : Problem) (fixedLevels : List Name) : MetaM (Option Problem) := do
  let schematic := problem.facts.filter (·.tyParams.size > 0)
  if schematic.isEmpty || schematic.any (·.tyParams.size != 1) then return none
  let candidates := (problem.sig.tycons.zipIdx.filter (·.1.arity == 0)).take 6
  for (_, index) in candidates do
    let type := Ty.con index []
    let saved ← saveState
    let candidate ← try
      let domain ← Interpret.interpTy problem.sig.resolver #[] type
      if domain.hasFVar || domain.hasMVar then pure none else
      let inhabited ← mkAppM ``Inhabited #[domain]
      if (← synthInstance? inhabited).isNone then pure none else
        let instances ← schematic.mapM fun fact => Fact.instantiate problem.sig fact #[type] fixedLevels
        if instances.any Option.isNone then pure none else
          let facts := instances.filterMap id
          if facts.any (fun fact => match problem.sig.checkFact fact with | .error _ => true | .ok _ => false) then pure none
          else pure (some { problem with facts := problem.facts.filter (·.tyParams.isEmpty) ++ facts })
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure none
    if candidate.isSome then return candidate
    saved.restore
  return none

open Monomorphize in
/-- Replace every polymorphic fact by its ground instances at the types it
meets (at most `limit` per fact, `rounds` rounds). A polymorphic fact without
any instance is dropped. -/
def Problem.monomorphize (p : Problem) (fixedLevels : List Name) (limit : Nat := 8)
    (rounds : Nat := 3) (select : Fact → Bool := fun _ => true)
    (extraGround : Array Occurrence := #[]) : MetaM Problem := do
  let polymorphic := p.facts.zipIdx.filter fun (f, _) => f.tyParams.size > 0 && select f
  -- Polymorphic facts that are not selected stay polymorphic.
  let kept := p.facts.filter fun f => f.tyParams.size > 0 && !select f
  if polymorphic.isEmpty then return p
  let env ← getEnv
  -- A type constructor is a class if its meaning's head, under the
  -- abstracted type parameters, is one.
  let rec head : Expr → Expr
    | .lam _ _ b _ => head b
    | .mdata _ e => head e
    | e => e.getAppFn
  let classTycons := (p.sig.tycons.zipIdx.filter fun (decl, _) =>
      match head decl.interp.value with
      | .const n _ => isClass env n
      | _ => false).map (·.2)
  let isClassType : Ty → Bool
    | .con c _ => classTycons.contains c
    | _ => false
  let mut ground := p.facts.filter (·.tyParams.isEmpty)
  let mut done : Std.HashSet (Nat × Array Ty) := {}
  let mut instantiated : Std.HashSet Nat := {}
  for _ in [:rounds] do
    let groundOccurrences := ground.foldl (fun acc f =>
      (occurrences f.body).foldl (fun acc o =>
        let os := match o with
          | .type t => (subTypes t).map Occurrence.type
          | o => #[o]
        os.foldl (fun acc o => if o.hasVar || acc.contains o then acc else acc.push o) acc)
        acc) (extraGround.filter (!·.hasVar))
    -- The types of the ground constants too: a function `f : α → β` of the
    -- goal that occurs only applied (`f x`) is the instance of a premise
    -- `∀ f : α → β, …`. Only for a fact with no instance otherwise: matched
    -- against every arrow, they would also instantiate `Finset.sum_congr`.
    let constantTypes := ground.foldl (fun acc f =>
      (occurrences f.body).foldl (fun acc o => match o with
        | .const c tys =>
          if tys.any Ty.hasVar then acc else match p.sig.consts[c]? with
            | some decl =>
              (subTypes (decl.type.subst tys.toArray)).foldl (fun acc t =>
                let o := Occurrence.type t
                if t.hasVar || acc.contains o || groundOccurrences.contains o then acc
                else acc.push o) acc
            | none => acc
        | _ => acc) acc) #[]
    let mut added := #[]
    for (fact, index) in polymorphic do
      let patterns := (occurrences fact.body).filter fun o => o.hasVar && o.informative
      trace[vampire] "IR ground instances of {fact.name}: {(substitutions fact.tyParams.size patterns groundOccurrences limit).size} candidate(s) from patterns {patterns.map fun o => match o with | .const c tys => s!"{p.sig.consts[c]!.name}{repr tys}" | .builtin b tys => s!"{repr b}{repr tys}" | .type t => s!"{repr t}"}"
      for viaConstants in [false, true] do
        if viaConstants && (instantiated.contains index || constantTypes.isEmpty) then break
        let occurrences := if viaConstants then groundOccurrences ++ constantTypes else groundOccurrences
        for tys in substitutions fact.tyParams.size patterns occurrences limit do
          -- Type parameters range over carrier types, never over class types.
          if tys.any isClassType then continue
          if done.contains (index, tys) then continue
          done := done.insert (index, tys)
          let saved ← saveState
          match ← (try fact.instantiate p.sig tys fixedLevels catch _ => pure none) with
          | some instance_ =>
            match p.sig.checkFact instance_ with
            | .ok _ =>
              added := added.push instance_
              instantiated := instantiated.insert index
            | .error e => trace[vampire] "IR ground instance of {fact.name} at {repr tys} is ill-typed: {e}"
          | none =>
            trace[vampire] "IR ground instance of {fact.name} at {repr tys} does not instantiate"
            saved.restore
    if added.isEmpty then break
    ground := ground ++ added
  return { p with facts := ground ++ kept }

/-- Whether a fact's type parameters may be instantiated independently at
types of any universes: each ranges over `Sort (… u)` for its own level
parameter `u` (not one of the declaration's `fixedLevels`). Otherwise
(`∀ β : Type`, or `{α β : Type u}` sharing `u`) an instantiation at types of
different universes may have no Lean counterpart. With universe erasure
disabled, such facts are grounded before polymorphic search. -/
def Fact.universeFree (fact : Fact) (fixedLevels : List Name) : Bool := Id.run do
  let mut seen : Array Name := #[]
  for (_, sort) in fact.tyParams do
    let .sort l := sort | return false
    let .param u := l.normalize.getLevelOffset | return false
    if fixedLevels.contains u || seen.contains u then return false
    seen := seen.push u
  return true

/-- The ground occurrences in a proof's steps: the instances a polymorphic
proof actually uses. -/
def Proof.DecodedProof.groundOccurrences (proof : Proof.DecodedProof) : Array Monomorphize.Occurrence :=
  proof.steps.foldl (fun acc step =>
    (Monomorphize.occurrences step.formula).foldl (fun acc o =>
      if o.hasVar || acc.contains o then acc else acc.push o) acc) #[]

/-- A smaller input for an independent ground refutation. Datatype laws
and bridges can contribute implicitly, so retain them even when uncited.
Choice reasoning over input symbols can depend on definitions Vampire
deleted without citing, so leave that problem whole. -/
def Problem.proofInputs? (p : Problem) (proof : Proof.DecodedProof) : Option Problem := Id.run do
  if proof.steps.any (fun step => (step.inference? >>= (·.choiceAxiom?)).any (!·.introduce)) then
    return none
  let cited := proof.steps.foldl (fun (acc : Std.HashSet Nat) step =>
    if let some i := step.fact? then acc.insert i else acc) {}
  if cited.isEmpty then return none
  let facts := (p.facts.zipIdx.filter fun (fact, i) => fact.role != .axiom || cited.contains i).map (·.1)
  if facts.size * 4 > p.facts.size * 3 then return none
  return some { p with facts }

/-- The universe levels of a problem's ground sorts (as rendered). -/
def Problem.sortLevels (p : Problem) : MetaM (Array Level) := do
  let mut levels := #[]
  let mut types : Array Ty := #[]
  -- Every ground type the facts mention: binder types, and the type
  -- arguments of built-ins and constants (a goal over `α : Type v` may
  -- mention `α` only as `mem α (Set α) …`).
  for fact in p.facts do
    for o in Monomorphize.occurrences fact.body do
      let tys := match o with
        | .type t => [t]
        | .builtin _ ts | .const _ ts => ts
      for t in tys do
        for t in Monomorphize.groundSubtypes t do
          unless t.hasVar || types.contains t do types := types.push t
  for t in types do
    let some e ← (try some <$> Interpret.interpTy p.sig.resolver #[] t catch _ => pure none) | continue
    let .sort l ← whnfD (← inferType e) | continue
    let l := l.normalize
    unless levels.contains l do levels := levels.push l
  return levels

end VampireHammer.IR
