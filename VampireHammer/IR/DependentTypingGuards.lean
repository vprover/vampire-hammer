import VampireHammer.IR.GuardedCarriers
import VampireHammer.Export.SearchBudget

namespace VampireHammer.DependentTypingGuard

open GuardedCarrier

universe u v w z
variable {I : Sort u} {J : Sort v} {B : I → Sort w} {C : J → Sort z} {i : I}

def validPair (index : B i → J) (s : Carrier B) (t : Carrier C) : Prop :=
  ∃ hs : valid i s, valid (index (decode i s hs)) t

def holdsPair (index : B i → J) (p : (x : B i) → C (index x) → Prop)
    (s : Carrier B) (t : Carrier C) : Prop :=
  ∃ hs : valid i s, ∃ ht : valid (index (decode i s hs)) t,
    p (decode i s hs) (decode (index (decode i s hs)) t ht)

theorem forallPair (index : B i → J) (p : (x : B i) → C (index x) → Prop) :
    (∀ x y, p x y) =
      (∀ s t, validPair index s t → holdsPair index p s t) := by
  apply propext
  constructor
  · intro h s t ⟨hs, ht⟩
    exact ⟨hs, ht, h _ _⟩
  · intro h x y
    have guard : validPair index (pack i x) (pack (index x) y) :=
      ⟨valid_pack i x, valid_pack (index x) y⟩
    obtain ⟨hs, ht, answer⟩ := h _ _ guard
    exact answer

theorem existsPair (index : B i → J) (p : (x : B i) → C (index x) → Prop) :
    (∃ x y, p x y) =
      (∃ s t, validPair index s t ∧ holdsPair index p s t) := by
  apply propext
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨pack i x, pack (index x) y, ⟨valid_pack i x, valid_pack (index x) y⟩,
      ⟨valid_pack i x, valid_pack (index x) y, h⟩⟩
  · rintro ⟨s, t, _, hs, ht, h⟩
    exact ⟨_, _, h⟩

theorem holdsNot (index : B i → J) (p : (x : B i) → C (index x) → Prop)
    (s : Carrier B) (t : Carrier C) :
    holdsPair index (fun x y => ¬ p x y) s t = (validPair index s t ∧ ¬ holdsPair index p s t) := by
  apply propext
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨⟨hs, ht⟩, fun ⟨_, _, hp⟩ => h hp⟩
  · rintro ⟨⟨hs, ht⟩, h⟩
    exact ⟨hs, ht, fun hp => h ⟨hs, ht, hp⟩⟩

theorem holdsAnd (index : B i → J) (p q : (x : B i) → C (index x) → Prop)
    (s : Carrier B) (t : Carrier C) :
    holdsPair index (fun x y => p x y ∧ q x y) s t =
      (holdsPair index p s t ∧ holdsPair index q s t) := by
  apply propext
  constructor
  · rintro ⟨hs, ht, hp, hq⟩
    exact ⟨⟨hs, ht, hp⟩, ⟨hs, ht, hq⟩⟩
  · rintro ⟨⟨hs, ht, hp⟩, ⟨_, _, hq⟩⟩
    exact ⟨hs, ht, hp, hq⟩

theorem holdsOr (index : B i → J) (p q : (x : B i) → C (index x) → Prop)
    (s : Carrier B) (t : Carrier C) :
    holdsPair index (fun x y => p x y ∨ q x y) s t =
      (holdsPair index p s t ∨ holdsPair index q s t) := by
  apply propext
  constructor
  · rintro ⟨hs, ht, hp | hq⟩
    · exact .inl ⟨hs, ht, hp⟩
    · exact .inr ⟨hs, ht, hq⟩
  · rintro (⟨hs, ht, hp⟩ | ⟨hs, ht, hq⟩)
    · exact ⟨hs, ht, .inl hp⟩
    · exact ⟨hs, ht, .inr hq⟩

theorem holdsImp (index : B i → J) (p q : (x : B i) → C (index x) → Prop)
    (s : Carrier B) (t : Carrier C) :
    holdsPair index (fun x y => p x y → q x y) s t =
      (validPair index s t ∧ (holdsPair index p s t → holdsPair index q s t)) := by
  apply propext
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨⟨hs, ht⟩, fun ⟨_, _, hp⟩ => ⟨hs, ht, h hp⟩⟩
  · rintro ⟨⟨hs, ht⟩, h⟩
    refine ⟨hs, ht, fun hp => ?_⟩
    obtain ⟨_, _, hq⟩ := h ⟨hs, ht, hp⟩
    exact hq

theorem packedPairValid (index : B i → J) (x : B i) (y : C (index x)) :
    validPair index (pack i x) (pack (index x) y) :=
  ⟨valid_pack i x, valid_pack (index x) y⟩

theorem appHoldsPair (index : B i → J) (p : (x : B i) → C (index x) → Prop)
    (x : B i) (y : C (index x)) :
    p x y = holdsPair index p (pack i x) (pack (index x) y) := by
  apply propext
  constructor
  · intro h
    exact ⟨valid_pack i x, valid_pack (index x) y, h⟩
  · rintro ⟨_, _, h⟩
    exact h

end VampireHammer.DependentTypingGuard

register_option vampire.irDependentTypingGuards : Bool := {
  defValue := true
  descr := "Relativize paired quantifiers in selected facts when the second fiber depends on the first value"
}

namespace VampireHammer.IR.DependentTypingGuards

open Lean Meta VampireHammer.DependentTypingGuard

private def binder? (e : Expr) (exists_ : Bool) : Option (Name × BinderInfo × Expr × Expr) :=
  if exists_ then
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam n d b bi => some (n, bi, d, b)
      | _ => none
    else none
  else match e with
    | .forallE n d b bi => some (n, bi, d, b)
    | _ => none

/-- The guarded grammar retains atomic binary predicates and the indicated
propositional connectives under a pair. It admits no data-level equality
across fibers and performs no interpretation of the predicate itself. -/
private def predicates? (x y : Expr) (e : Expr) (fuel : Nat := 8) : Option (Array Expr) := do
  let fuel + 1 := fuel | none
  let e := e.consumeMData
  if e.isAppOfArity ``Not 1 then return ← predicates? x y e.appArg! fuel
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    return (← predicates? x y e.appFn!.appArg! fuel) ++ (← predicates? x y e.appArg! fuel)
  if let .forallE _ antecedent consequent _ := e then
    unless !consequent.hasLooseBVars do none
    return (← predicates? x y antecedent fuel) ++ (← predicates? x y consequent fuel)
  let .app (.app relation a) b := e | none
  unless a == x && b == y && !relation.containsFVar x.fvarId! && !relation.containsFVar y.fvarId! do none
  return #[relation]

private structure Bridge where
  parameters : Array Expr
  predicates : Array Expr
  equality : Expr

private def bridge? (e : Expr) (exists_ : Bool) : MetaM (Option Bridge) := do
  let some (name, bi, .app firstFamily firstIndex, body) := binder? e exists_ | return none
  let firstType := mkApp firstFamily firstIndex
  if bi.isInstImplicit || (← isProp firstType) then return none
  withLocalDecl name bi firstType fun x => do
    let some (name, bi, .app secondFamily index, body) := binder? (body.instantiate1 x) exists_ |
      return none
    unless index.containsFVar x.fvarId! && !secondFamily.containsFVar x.fvarId! do return none
    if bi.isInstImplicit || (← isProp (mkApp secondFamily index)) then return none
    let indexFn ← mkLambdaFVars #[x] index
    withLocalDecl name bi (mkApp secondFamily index) fun y => do
      let body := body.instantiate1 y
      let some predicates := predicates? x y body | return none
      let predicate ← mkLambdaFVars #[x, y] body
      let parameters := #[firstFamily, secondFamily, firstIndex, indexFn.eta]
      let rule := if exists_ then ``existsPair else ``forallPair
      let equality ← mkAppOptM rule (#[none, none] ++ parameters.map some ++ #[some predicate.eta])
      return some { parameters, predicates, equality }

private def tryBridge (e : Expr) (exists_ : Bool) : MetaM (Option Bridge) := do
  try withNewMCtxDepth (bridge? e exists_) catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return none

/-- Append exact consequences of selected paired universal statements only
when the same predicate occurs under a paired existential or at observed
arguments in the goal. The selected premise remains in the source array. -/
def encode (sources : Array Source) (collected : Std.HashSet Name) : MetaM (Array Source × Array Source) := do
  unless vampire.irDependentTypingGuards.get (← getOptions) do return (sources, #[])
  let candidate (s : Source) : Bool :=
    s.role == .axiom && collected.contains s.name &&
      (match s.statement with
       | .forallE _ (.app ..) (.forallE _ (.app _ index) _ _) _ => index.hasLooseBVar 0
       | _ => false)
  let candidates := sources.filter candidate
  if candidates.isEmpty then return (sources, #[])
  let budget ← Export.SearchBudget.create 1200
  let some result ← budget.run (do
    let mut bridges : Array (Bridge × Source) := #[]
    let mut theorems : SimpTheorems := {}
    for lemma in [``holdsNot, ``holdsAnd, ``holdsOr, ``holdsImp] do
      theorems ← theorems.addConst lemma
    let context ← Simp.mkContext { maxSteps := 512 } #[theorems] (← getSimpCongrTheorems)
    for source in candidates.take 8 do
      let some proof := source.proof? | continue
      let some bridge ← tryBridge source.statement false | continue
      let some (_, _, statement) := (← inferType bridge.equality).eq? | continue
      let proof ← mkEqMP bridge.equality proof
      let (normalized, _) ← simp statement context
      let proof ← match normalized.proof? with
        | some equality => mkEqMP equality proof
        | none => pure proof
      bridges := bridges.push (bridge, { source with
        name := source.name ++ `typing_guard
        statement := normalized.expr
        proof? := some proof })
    if bridges.isEmpty then return (sources, #[])
    let used ← IO.mkRef ({} : Std.HashSet (Array Expr))
    let guards ← IO.mkRef (#[] : Array Source)
    let lctx ← getLCtx
    let defaults := Simp.mkDefaultMethodsCore {}
    let methods := { defaults with pre := fun e => do
      if e.isAppOfArity ``Exists 2 then
        let some bridge ← tryBridge e true | return .continue
        unless bridges.any (fun (premise, _) => premise.parameters == bridge.parameters &&
            premise.predicates.any bridge.predicates.contains) do return .continue
        let some (_, _, rhs) := (← inferType bridge.equality).eq? | return .continue
        used.modify (·.insert bridge.parameters)
        return .visit { expr := rhs, proof? := some bridge.equality }
      let .app (.app relation x) y := e | return .continue
      if (← guards.get).size >= 8 || (e.hasAnyFVar fun id => !lctx.contains id) then
        return .continue
      let some (bridge, _) := bridges.find? (·.1.predicates.contains relation) | return .continue
      try
        let leading := #[none, none] ++ bridge.parameters.map some
        let equality ← mkAppOptM ``appHoldsPair (leading ++ #[some relation, some x, some y])
        let some (_, _, rhs) := (← inferType equality).eq? | return .continue
        let proof ← mkAppOptM ``packedPairValid (leading ++ #[some x, some y])
        let statement ← inferType proof
        let i := (← guards.get).size
        guards.modify (·.push {
          name := (`dependent_pair_valid).appendIndexAfter i
          statement := statement
          proof? := some proof })
        used.modify (·.insert bridge.parameters)
        return .done { expr := rhs, proof? := some equality }
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        return .continue }
    let rewritten ← sources.mapM fun source => do
      unless source.role == .negatedConjecture do return source
      let some proof := source.proof? | return source
      let (result, _) ← Simp.main source.statement context (methods := methods)
      let some equality := result.proof? | return source
      return { source with statement := result.expr, proof? := some (← mkEqMP equality proof) }
    let used ← used.get
    if used.isEmpty then return (sources, #[])
    trace[vampire] "dependent typing guards: {used.size} matched dependent pair(s)"
    let rawGoals := (sources.zip rewritten).filterMap fun (old, new) =>
      if old.role == .negatedConjecture && old.statement != new.statement then
        some { old with role := .axiom, name := old.name ++ `unguarded }
      else none
    let relevant := bridges.filterMap fun (bridge, source) =>
      if used.contains bridge.parameters then some source else none
    return (rewritten ++ (← guards.get) ++ relevant, rawGoals))
    | return (sources, #[])
  return result

/-- Use a guarded consequence of the current negated goal as an ordinary
proved assertion for incremental refinement. Its distinguished source is
still present in the base translation. -/
def targeted (selected goals : Array Source) : MetaM (Array Source) := do
  let names := selected.foldl (fun names source => names.insert source.name) ({} : Std.HashSet Name)
  let original := goals ++ selected
  let (enriched, _) ← encode original names
  let facts := enriched.extract original.size enriched.size
  if facts.isEmpty then return #[]
  let goalConsequences := (goals.zip enriched).filterMap fun (old, new) =>
    if old.statement == new.statement then none
    else some { new with role := .axiom, name := old.name ++ `typing_guard }
  return goalConsequences ++ facts

end VampireHammer.IR.DependentTypingGuards
