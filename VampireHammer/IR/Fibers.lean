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

/-- Dependent predicates are the curried predicates on the packed fibers. -/
theorem forall_pred {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a → Prop) → Prop) :
    (∀ p, q p) = ∀ P : PSigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun h P => h _, fun h p => h (pred p)⟩

theorem exists_pred {α : Sort u} {β : α → Sort v} (q : ((a : α) → β a → Prop) → Prop) :
    (∃ p, q p) = ∃ P : PSigma β → Prop, q (fun x t => P ⟨x, t⟩) :=
  propext ⟨fun ⟨p, h⟩ => ⟨pred p, h⟩, fun ⟨P, h⟩ => ⟨_, h⟩⟩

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

/-- The local type families the sources mention. -/
def families (sources : Array Source) : MetaM (Array Expr) := do
  let mut found : Array Expr := #[]
  for source in sources do
    for fvarId in ← mentionedLocals source.statement do
      let x := mkFVar fvarId
      if found.contains x then continue
      if (← family? x).isSome then found := found.push x
  return found

/-- The local dependent predicates `p : (a : α) → β a → Prop` over `β`. -/
private def predicates (sources : Array Source) (β : Expr) : MetaM (Array Expr) := do
  let mut found : Array Expr := #[]
  for source in sources do
    for fvarId in ← mentionedLocals source.statement do
      let p := mkFVar fvarId
      if found.contains p then continue
      let ok ← forallTelescopeReducing (← inferType p) fun xs body => do
        unless xs.size == 2 && body.isProp do return false
        isDefEq (← inferType xs[1]!) (mkApp β xs[0]!)
      if ok then found := found.push p
  return found

/-- The bridge lemmas instantiated at the local families. -/
private def theorems (sources : Array Source) (families : Array Expr) : MetaM SimpTheorems := do
  let mut theorems : SimpTheorems := {}
  for β in families do
    let some (α, u, v) ← family? β | continue
    let at_ (n : Name) := mkAppN (mkConst (`VampireHammer.Fiber ++ n) [u, v]) #[α, β]
    for n in [`eq_eq_mk, `mk_eq_pack, `fun_eq_eq_pack, `mk_fst_snd, `forall_mk, `exists_mk,
        `forall_pred, `exists_pred] do
      theorems ← theorems.add (.other (`fiber ++ n)) #[] (at_ n)
    for p in ← predicates sources β do
      theorems ← theorems.add (.other `fiber.app_eq_pred) #[] (mkApp (at_ `app_eq_pred) p)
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
  let families ← families sources
  if families.isEmpty then return sources
  let theorems ← theorems sources families
  let context ← Simp.mkContext { maxSteps := 4096 } #[theorems] (← getSimpCongrTheorems)
  let sources ← sources.mapM fun source => do
    let some proof := source.proof? | return source
    unless (← mentionedLocals source.statement).any (families.contains ∘ mkFVar) do
      return source
    let saved ← saveState
    tryCatchRuntimeEx (withMaxHeartbeats 4000 do
      let (result, _) ← simp source.statement context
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
