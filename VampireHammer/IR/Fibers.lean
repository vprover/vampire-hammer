import Lean
import VampireHammer.IR.Instances
import VampireHammer.Lemma

/-!
# Dependent families

A goal over a type family `β : α → Sort v` (`f : (a : α) → β a`, with fibers
`β x` over a bound `x`) has no rank-1 simply typed counterpart: an IR sort
cannot depend on a term. The facts of such a problem are rewritten, with
proofs, into a form over the single type `PSigma β`, whose elements pack a
fiber element with its index:

* a dependent function `g` is used through `pack g : α → PSigma β`,
  `pack g x = ⟨x, g x⟩`;
* a dependent predicate `p : (a : α) → β a → Prop` through
  `pred p : PSigma β → Prop`, `pred p ⟨x, t⟩ = p x t` (definitionally);
* an equation `u = v` in a fiber `β e` is `⟨e, u⟩ = ⟨e, v⟩`, and an
  equation of dependent functions `f = g` is `pack f = pack g`;
* a binder pair `(x : α) (b : β x)` is one binder `s : PSigma β`, and a
  binder `p : (a : α) → β a → Prop` one `P : PSigma β → Prop`
  (`p = fun x t => P ⟨x, t⟩`).
* a binder `f : (a : α) → β a` is one binder `s : α → PSigma β`,
  guarded by `∀ i, (s i).1 = i`. The guard is an antecedent for a universal
  quantifier and a conjunct for an existential quantifier.

The rewritten fact is proved from the original (`Eq.mp` of the rewriting, or
the original proof applied to `s.1 s.2`), so search and replay are unchanged.
-/

namespace VampireHammer.Fiber

universe u v

/-- A dependent function as a function into the packed fibers. -/
def pack {α : Sort u} {β : α → Sort v} (f : (a : α) → β a) (x : α) : PSigma β := ⟨x, f x⟩

/-- A dependent predicate as a predicate on the packed fibers. -/
def pred {α : Sort u} {β : α → Sort v} (p : (a : α) → β a → Prop) (s : PSigma β) : Prop :=
  p s.1 s.2

theorem eq_eq_mk {α : Sort u} {β : α → Sort v} {e : α} (x y : β e) :
    (x = y) = (PSigma.mk e x = PSigma.mk e y) := by
  apply propext
  constructor
  · intro h; rw [h]
  · intro h; exact eq_of_heq (PSigma.mk.inj h).2

theorem mk_eq_pack {α : Sort u} {β : α → Sort v} (g : (a : α) → β a) (x : α) :
    PSigma.mk x (g x) = pack g x := rfl

theorem app_eq_pred {α : Sort u} {β : α → Sort v} (p : (a : α) → β a → Prop) (x : α) (t : β x) :
    p x t = pred p ⟨x, t⟩ := rfl

theorem fun_eq_eq_pack {α : Sort u} {β : α → Sort v} (f g : (a : α) → β a) :
    (f = g) = (pack f = pack g) := by
  apply propext
  constructor
  · intro h; rw [h]
  · intro h
    funext x
    exact eq_of_heq (PSigma.mk.inj (congrFun h x)).2

theorem mk_fst_snd {α : Sort u} {β : α → Sort v} (s : PSigma β) : PSigma.mk s.1 s.2 = s := rfl

theorem fst_pack {α : Sort u} {β : α → Sort v} (g : (a : α) → β a) (x : α) :
    (pack g x).1 = x := rfl

theorem fst_mk {α : Sort u} {β : α → Sort v} (e : α) (t : β e) : (PSigma.mk (β := β) e t).1 = e := rfl

theorem forall_mk {α : Sort u} {β : α → Sort v} (q : (a : α) → β a → Prop) :
    (∀ x (b : β x), q x b) = ∀ s : PSigma β, q s.1 s.2 :=
  propext ⟨fun h s => h s.1 s.2, fun h x b => h ⟨x, b⟩⟩

theorem exists_mk {α : Sort u} {β : α → Sort v} (q : (a : α) → β a → Prop) :
    (∃ x, ∃ b : β x, q x b) = ∃ s : PSigma β, q s.1 s.2 :=
  propext ⟨fun ⟨x, b, h⟩ => ⟨⟨x, b⟩, h⟩, fun ⟨s, h⟩ => ⟨s.1, s.2, h⟩⟩

/-- Use the sum already present in the problem when its fibres are in `Type`. -/
theorem forall_mk_sigma {α : Type u} {β : α → Type v} (q : (a : α) → β a → Prop) :
    (∀ x (b : β x), q x b) = ∀ s : Sigma β, q s.1 s.2 :=
  propext ⟨fun h s => h s.1 s.2, fun h x b => h ⟨x, b⟩⟩

theorem exists_mk_sigma {α : Type u} {β : α → Type v} (q : (a : α) → β a → Prop) :
    (∃ x, ∃ b : β x, q x b) = ∃ s : Sigma β, q s.1 s.2 :=
  propext ⟨fun ⟨x, b, h⟩ => ⟨⟨x, b⟩, h⟩, fun ⟨s, h⟩ => ⟨s.1, s.2, h⟩⟩

theorem mk_sigma_fst_snd {α : Type u} {β : α → Type v} (s : Sigma β) :
    Sigma.mk s.1 s.2 = s := by
  cases s
  rfl

/-- The dependent predicate on an observed type-valued sum. -/
def sigmaPred {α : Type u} {β : α → Type v} (p : (a : α) → β a → Prop)
    (s : Sigma β) : Prop :=
  p s.1 s.2

theorem app_eq_sigmaPred {α : Type u} {β : α → Type v} (p : (a : α) → β a → Prop)
    (x : α) (t : β x) : p x t = sigmaPred p ⟨x, t⟩ :=
  rfl

theorem forall_sigmaPred {α : Type u} {β : α → Type v} (q : ((a : α) → β a → Prop) → Prop) :
    (∀ p, q p) = ∀ P : Sigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun h P => h (fun x t => P ⟨x, t⟩), fun h p => h (sigmaPred p)⟩

theorem exists_sigmaPred {α : Type u} {β : α → Type v} (q : ((a : α) → β a → Prop) → Prop) :
    (∃ p, q p) = ∃ P : Sigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun ⟨p, h⟩ => ⟨sigmaPred p, h⟩, fun ⟨P, h⟩ => ⟨fun x t => P ⟨x, t⟩, h⟩⟩

/-- Dependent predicates are the curried predicates on the packed fibers. -/
theorem forall_pred {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a → Prop) → Prop) :
    (∀ p, q p) = ∀ P : PSigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun h P => h (fun x t => P ⟨x, t⟩), fun h p => h (pred p)⟩

theorem exists_pred {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a → Prop) → Prop) :
    (∃ p, q p) = ∃ P : PSigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun ⟨p, h⟩ => ⟨pred p, h⟩, fun ⟨P, h⟩ => ⟨fun x t => P ⟨x, t⟩, h⟩⟩

/-- Recover a dependent function using the section's index equalities. -/
def unpack {α : Sort u} {β : α → Sort v} (s : α → PSigma β)
    (hs : ∀ i, (s i).1 = i) (i : α) : β i :=
  hs i ▸ (s i).2

private theorem transport_heq {α : Sort u} {β : α → Sort v} {i j : α}
    (h : i = j) (x : β i) : HEq (h ▸ x) x := by
  cases h
  rfl

theorem pack_unpack {α : Sort u} {β : α → Sort v} (s : α → PSigma β)
    (hs : ∀ i, (s i).1 = i) : pack (unpack s hs) = s := by
  funext i
  exact PSigma.ext (hs i).symm (transport_heq (hs i) (s i).2)

theorem mk_transport {α : Sort u} {β : α → Sort v} {i j : α}
    (h : i = j) (x : β i) : PSigma.mk j (h ▸ x) = PSigma.mk i x := by
  cases h
  rfl

/-- A predicate on dependent functions, extended by false outside the sections. -/
def sectionPred {α : Sort u} {β : α → Sort v} (p : ((a : α) → β a) → Prop)
    (s : α → PSigma β) : Prop :=
  ∃ hs : ∀ i, (s i).1 = i, p (unpack s hs)

theorem sectionPred_pack {α : Sort u} {β : α → Sort v} (p : ((a : α) → β a) → Prop)
    (f : (a : α) → β a) : sectionPred p (pack f) = p f :=
  propext ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨fst_pack f, hp⟩⟩

theorem app_eq_sectionPred {α : Sort u} {β : α → Sort v} (p : ((a : α) → β a) → Prop)
    (f : (a : α) → β a) : p f = sectionPred p (pack f) :=
  (sectionPred_pack p f).symm

theorem forall_section {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a) → Prop) :
    (∀ f, q f) = ∀ s : α → PSigma β, ∀ hs : ∀ i, (s i).1 = i, q (unpack s hs) :=
  propext ⟨fun h s hs => h (unpack s hs), fun h f => h (pack f) (fst_pack f)⟩

theorem exists_section {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a) → Prop) :
    (∃ f, q f) = ∃ s : α → PSigma β, ∃ hs : ∀ i, (s i).1 = i, q (unpack s hs) :=
  propext ⟨fun ⟨f, h⟩ => ⟨pack f, fst_pack f, h⟩, fun ⟨s, hs, h⟩ => ⟨unpack s hs, h⟩⟩

theorem forall_sectionPred {α : Sort u} {β : α → Sort v}
    (q : (((a : α) → β a) → Prop) → Prop) :
    (∀ p, q p) = ∀ P : (α → PSigma β) → Prop, q (fun f => P (pack f)) := by
  apply propext
  refine ⟨fun h P => h _, fun h p => ?_⟩
  have hp : (fun f => sectionPred p (pack f)) = p :=
    funext (sectionPred_pack p)
  exact hp ▸ h (sectionPred p)

theorem exists_sectionPred {α : Sort u} {β : α → Sort v}
    (q : (((a : α) → β a) → Prop) → Prop) :
    (∃ p, q p) = ∃ P : (α → PSigma β) → Prop, q (fun f => P (pack f)) := by
  apply propext
  refine ⟨fun ⟨p, h⟩ => ⟨sectionPred p, ?_⟩, fun ⟨P, h⟩ => ⟨_, h⟩⟩
  have hp : (fun f => sectionPred p (pack f)) = p := funext (sectionPred_pack p)
  exact hp.symm ▸ h

end VampireHammer.Fiber

namespace VampireHammer.IR.Fibers

open Lean Meta

/-- The type family `β : α → Sort v` with `α` and its levels, if `e` is one. -/
private def family? (e : Expr) : MetaM (Option (Expr × Level × Level)) := do
  let .forallE _ α body _ ← whnf (← inferType e) | return none
  if body.hasLooseBVars then return none
  let .sort v := body | return none
  -- A predicate `α → Prop` is no family of types: its fibers hold proofs.
  if v.normalize == .zero then return none
  let .sort u ← whnf (← inferType α) | return none
  return some (α, u, v)

/-- The locals `e` mentions, also through the types of those locals
(`β` for `p a b` with `p : (a : α) → β a → Prop`). -/
private partial def mentionedLocals (e : Expr) : MetaM (Array FVarId) := do
  let mut seen : Array FVarId := #[]
  let mut todo := (collectFVars {} e).fvarIds.toList
  while !todo.isEmpty do
    let x :: rest := todo | break
    todo := rest
    if seen.contains x then continue
    seen := seen.push x
    let some decl := (← getLCtx).find? x | continue
    todo := todo ++ (collectFVars {} (← instantiateMVars decl.type)).fvarIds.toList
  return seen


private structure Occurrences where
  sourceLocals : Array (Array FVarId)
  localTypes : Array (Expr × Expr)
  dependentTypes : Std.HashSet Expr := {}
  sums : Array Expr := #[]

/-- Collect the observed types once within the export's local context. -/
private def occurrences (sources : Array Source) (sections : Bool) : MetaM Occurrences := do
  let sourceLocals ← sources.mapM fun source => mentionedLocals source.statement
  let mut seen : Std.HashSet FVarId := {}
  let mut localTypes := #[]
  for locals in sourceLocals do
    for id in locals do
      unless seen.contains id do
        seen := seen.insert id
        localTypes := localTypes.push (mkFVar id, ← instantiateMVars (← id.getType))
  let dependentTypes ← IO.mkRef ({} : Std.HashSet Expr)
  let sums ← IO.mkRef #[]
  for statement in (sources.map (·.statement)) ++ (localTypes.map (·.2)) do
    statement.forEach fun e => do
      if e.isAppOfArity ``Sigma 2 then
        sums.modify fun seen => if seen.contains e then seen else seen.push e
      if sections then
        let .forallE _ _ body _ := e | return
        let .app β (.bvar 0) := body.consumeMData | return
        unless β.hasLooseBVars || β.hasMVar do
          dependentTypes.modify (·.insert β.eta)
  return { sourceLocals, localTypes, dependentTypes := ← dependentTypes.get, sums := ← sums.get }

/-- The local type families the sources mention, and named families at
observed dependent function types when section encoding is enabled. -/
private def familyKeys (observed : Occurrences) : MetaM (Array Expr) := do
  let mut found : Array Expr := #[]
  for (x, _) in observed.localTypes do
    unless (← family? x).isNone do found := found.push x
  for β in observed.dependentTypes.toArray do
    if β.isFVar then continue
    let some (α, _, _) ← family? β | continue
    unless (← whnf α).isSort do found := found.push β
  return found

def families (sources : Array Source) (sections : Bool := false) : MetaM (Array Expr) := do
  familyKeys (← occurrences sources sections)

private def mentionsFamily (statement : Expr) (locals : Array FVarId)
    (observed : Occurrences) (families : Array Expr) : Bool := Id.run do
  if locals.any (families.contains ∘ mkFVar) then return true
  let named := families.filter fun family => !family.isFVar
  if named.isEmpty then return false
  if (statement.find? named.contains).isSome then return true
  return observed.localTypes.any fun (x, type) =>
    locals.contains x.fvarId! && (type.find? named.contains).isSome

/-- The local dependent predicates `p : (a : α) → β a → Prop` over `β`. -/
private def predicates (observed : Occurrences) (β : Expr) : MetaM (Array Expr) := do
  let candidates := observed.localTypes.filter fun (_, type) =>
    (type.find? (· == β)).isSome
  let predicates ← candidates.filterM fun (_, type) =>
    forallTelescopeReducing type fun xs body => do
      unless xs.size == 2 && body.isProp do return false
      isDefEq (← inferType xs[1]!) (mkApp β xs[0]!)
  return predicates.map (·.1)

/-- Observed predicates whose argument is a dependent function in this family. -/
private def sectionPredicates (sources : Array Source) (observed : Occurrences)
    (β : Expr) : MetaM (Array Expr) := do
  let candidates ← IO.mkRef ({} : Std.HashSet Expr)
  if observed.dependentTypes.contains β.eta then
    let env ← getEnv
    for (source, locals) in sources.zip observed.sourceLocals do
      unless mentionsFamily source.statement locals observed #[β] do continue
      source.statement.forEach fun e => do
        let .app p _ := e | return
        let .const name _ := p.getAppFn | return
        -- Class-backed predicates such as membership use dedicated alignment
        -- rules. Keep their original heads visible to that pass.
        unless p.hasLooseBVars || p.hasMVar || (env.getProjectionFnInfo? name).any (·.fromClass) ||
            (β.isFVar && !p.containsFVar β.fvarId!) do
          candidates.modify (·.insert p)
  let locals := observed.localTypes.filter fun (_, type) => (type.find? (· == β)).isSome
  let globals ← (← candidates.get).toArray.mapM fun p => return (p, ← inferType p)
  let mut found : Array Expr := #[]
  for (p, type) in locals ++ globals do
    let ok ← forallTelescopeReducing type fun xs body => do
      unless xs.size == 1 && body.isProp do return false
      forallTelescopeReducing (← inferType xs[0]!) fun ys fiber => do
        unless ys.size == 1 do return false
        isDefEq fiber (mkApp β ys[0]!)
    if ok then found := found.push p
  return found

/-- A `Sigma β` already occurring in a source or in the type of a local it
mentions can serve as the carrier for quantifiers over pairs in that family. -/
private def observedSigma? (observed : Occurrences) (β : Expr) : Option Expr :=
  observed.sums.find? (fun sum => sum.appArg!.eta == β.eta)

/-- The bridge lemmas instantiated at the local families. -/
private def theorems (sources : Array Source) (observed : Occurrences)
    (families : Array Expr) (sections : Bool) : MetaM SimpTheorems := do
  let mut theorems : SimpTheorems := {}
  for β in families do
    let some (α, u, v) ← family? β | continue
    let at_ (n : Name) := mkAppN (mkConst (`VampireHammer.Fiber ++ n) [u, v]) #[α, β]
    for n in [`eq_eq_mk, `mk_eq_pack, `fun_eq_eq_pack, `mk_fst_snd] do
      theorems ← theorems.add (.other (`fiber ++ n)) #[] (at_ n)
    let predicates ← predicates observed β
    if let some carrier := observedSigma? observed β then
      let levels := carrier.getAppFn.constLevels!
      let arguments := carrier.getAppArgs
      let atSigma (n : Name) := mkAppN (mkConst (`VampireHammer.Fiber ++ n) levels) arguments
      for n in [`forall_mk_sigma, `exists_mk_sigma, `mk_sigma_fst_snd,
          `forall_sigmaPred, `exists_sigmaPred] do
        theorems ← theorems.add (.other (`fiber ++ n)) #[] (atSigma n)
      for p in predicates do
        theorems ← theorems.add (.other `fiber.app_eq_sigmaPred) #[] (mkApp (atSigma `app_eq_sigmaPred) p)
    else
      for n in [`forall_mk, `exists_mk, `forall_pred, `exists_pred] do
        theorems ← theorems.add (.other (`fiber ++ n)) #[] (at_ n)
      for p in predicates do
        theorems ← theorems.add (.other `fiber.app_eq_pred) #[] (mkApp (at_ `app_eq_pred) p)
    if sections then
      for n in [`forall_section, `exists_section, `forall_sectionPred, `exists_sectionPred,
          `pack_unpack, `mk_transport] do
        theorems ← theorems.add (.other (`fiber ++ n)) #[] (at_ n)
      for p in ← sectionPredicates sources observed β do
        theorems ← theorems.add (.other `fiber.app_eq_sectionPred) #[] (mkApp (at_ `app_eq_sectionPred) p)
  if sections then
    theorems ← theorems.add (.decl ``exists_prop) #[] (mkConst ``exists_prop)
  return theorems

/-- The closed packed functions `pack g` and pairs `⟨e, t⟩` in `e`. -/
private partial def packedTerms (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut stack := [e]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    if !e.hasLooseBVars && !found.contains e &&
        (e.isAppOfArity ``VampireHammer.Fiber.pack 3 || e.isAppOfArity ``PSigma.mk 4) then
      found := found.push e
    match e with
    | .app f a => stack := f :: a :: stack
    | .lam _ d b _ | .forallE _ d b _ => stack := d :: b :: stack
    | .letE _ t v b _ => stack := t :: v :: b :: stack
    | .mdata _ e | .proj _ _ e => stack := e :: stack
    | _ => pure ()
  return found

/-- The first projections of the packed terms of the encoded sources:
`∀ x, (pack g x).1 = x` and `⟨e, t⟩.1 = e`. They are definitional, but stated
for each term, as a fact over all `g` would quantify over dependent functions
again. -/
private def projections (sources : Array Source) : MetaM (Array Source) := do
  let terms := sources.foldl (fun acc s => (packedTerms s.statement).foldl
    (fun acc e => if acc.contains e then acc else acc.push e) acc) #[]
  let mut facts := #[]
  for e in terms do
    let fn := e.getAppFn
    let args := e.getAppArgs
    let lemma := if e.isAppOf ``PSigma.mk then ``VampireHammer.Fiber.fst_mk
      else ``VampireHammer.Fiber.fst_pack
    let proof := mkAppN (mkConst lemma fn.constLevels!) args
    let proof ← if e.isAppOf ``PSigma.mk then pure proof
      else withLocalDeclD `x args[0]! fun x => mkLambdaFVars #[x] (mkApp proof x)
    facts := facts.push { name := Name.mkSimple s!"fiber_fst_{facts.size}", statement := ← inferType proof
                          proof? := some proof }
  return facts

/-- The sources with the goal-local type families encoded through `PSigma`
(see the module documentation); a fact that fails to rewrite is kept. -/
def encode (sources : Array Source) : MetaM (Array Source) := do
  let sections := vampire.irGuardedSections.get (← getOptions)
  let observed ← occurrences sources sections
  let families ← familyKeys observed
  if families.isEmpty then return sources
  let congruences ← getSimpCongrTheorems
  let config : Simp.Config := { maxSteps := 4096 }
  let context ← Simp.mkContext config #[← theorems sources observed families sections] congruences
  let fallback ← IO.mkRef (none : Option Simp.Context)
  let sources ← (sources.zip observed.sourceLocals).mapM fun (source, locals) => do
    let some proof := source.proof? | return source
    unless mentionsFamily source.statement locals observed families do
      return source
    let saved ← saveState
    tryCatchRuntimeEx (withMaxHeartbeats 4000 do
      let (result, _) ← simp source.statement context
      let result ← if sections &&
          (result.expr.find? (·.isConstOf ``VampireHammer.Fiber.unpack)).isSome then
        saved.restore
        let context ← match ← fallback.get with
          | some context => pure context
          | none =>
            let context ← Simp.mkContext config #[← theorems sources observed families false] congruences
            fallback.set (some context)
            pure context
        Prod.fst <$> simp source.statement context
        else pure result
      let statement ← instantiateMVars result.expr
      if statement == source.statement || statement.hasMVar then
        saved.restore
        return source
      let proof ← match result.proof? with
        | some equality => mkEqMP equality proof
        | none => mkExpectedTypeHint proof statement
      trace[vampire] "fibers: {source.name}: {statement}"
      return { source with statement, proof? := some proof })
      fun error => do
        if error.isInterrupt then throw error
        trace[vampire] "fibers: {source.name} failed: {error.toMessageData}"
        saved.restore
        return source
  return sources ++ (← projections sources)

end VampireHammer.IR.Fibers
