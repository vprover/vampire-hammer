import VampireHammer.IR.Instances
import VampireHammer.Export.SearchBudget

register_option vampire.irProofSelectorProjection : Bool := {
  defValue := true
  descr := "Project eligible proof-dependent selectors to guarded existential consequences on the focused route"
}

namespace VampireHammer.IR.ProofSelectorProjection

open Lean Meta

private def abstractSelector (body selector witness : Expr) : Expr :=
  body.replace fun e => if e == selector then some witness else none

private def isConstructor (env : Environment) (head : Expr) : Bool :=
  match head.constName?.bind env.find? with
  | some (.ctorInfo _) => true
  | _ => false

private def admittedHead (env : Environment) (selector goal : Expr) : Bool :=
  match selector.getAppFn with
  | .const name _ => !isConstructor env selector.getAppFn && (goal.find? (·.isConstOf name)).isNone
  | .fvar id => !goal.containsFVar id
  | .proj name field _ => (goal.find? fun
      | .proj other index _ => name == other && field == index
      | _ => false).isNone
  | _ => false

/-- The declared result sort of a head, without opening a telescope or
reducing definitions. Unknown results remain eligible for the checked pass. -/
private def resultSort? (env : Environment) (lctx : LocalContext) (earlier : List Expr)
    (head : Expr) : Option Level := do
  let sort (type : Expr) : Option Level :=
    match type.getForallBody.consumeMData with
    | .sort level => some level
    | _ => none
  match head with
  | .const name levels =>
    let decl ← env.find? name
    return (← sort decl.type).instantiateParams decl.levelParams levels
  | .fvar id => sort (← lctx.find? id).type
  | .bvar index => sort (← earlier[index]?)
  | _ => none

/-- Test the shape required by the checked pass without constructing any
locals. Most algebraic binders range over data or have no dependent uses. -/
partial def eligible (env : Environment) (lctx : LocalContext) (statement : Expr)
    (earlier : List Expr := []) : Bool :=
  match statement.consumeMData with
  | .forallE _ domain body bi =>
    let possibleProof := !bi.isInstImplicit && !domain.isSort &&
      !(resultSort? env lctx earlier domain.getAppFn).any Level.isNeverZero
    (possibleProof && containsSelector env lctx (domain :: earlier) body 0) ||
      eligible env lctx body (domain :: earlier)
  | _ => false
where
  containsSelector (env : Environment) (lctx : LocalContext) (scope : List Expr)
      (e : Expr) (index : Nat) : Bool :=
    e.hasLooseBVar index && match e with
    | .app fn arg =>
      (arg == .bvar index && !isConstructor env fn.getAppFn &&
        !(resultSort? env lctx scope fn.getAppFn).any Level.isZero) ||
        containsSelector env lctx scope fn index || containsSelector env lctx scope arg index
    | .forallE _ domain body _ | .lam _ domain body _ =>
      containsSelector env lctx scope domain index ||
        containsSelector env lctx (domain :: scope) body (index + 1)
    | .letE _ type value body _ =>
      containsSelector env lctx scope type index || containsSelector env lctx scope value index ||
        containsSelector env lctx (type :: scope) body (index + 1)
    | .mdata _ body | .proj _ _ body => containsSelector env lctx scope body index
    | _ => false

/-- `∀ xs h, R (pick h)` entails `∀ xs, P → ∃ w, R w`. The original
proof supplies the witness, without an inhabitance assumption for its type. -/
def project? (source : Source) (goal : Expr) : MetaM (Option Source) := do
  let some proof := source.proof? | return none
  unless source.role == .axiom && source.statement.isForall do return none
  let env ← getEnv
  forallTelescope source.statement fun xs body => do
    let types ← xs.mapM inferType
    for h in xs do
      unless body.containsFVar h.fvarId! do continue
      if (← h.fvarId!.getDecl).binderInfo.isInstImplicit then continue
      unless ← isProof h do continue
      if types.any (·.containsFVar h.fvarId!) then continue
      let some selector := body.find? (fun e => e.isApp && !e.hasLooseBVars &&
          e.getAppArgs.contains h && admittedHead env e goal &&
          !(abstractSelector body e (mkConst ``True)).containsFVar h.fvarId!) | continue
      let type ← inferType selector
      if type.containsFVar h.fvarId! || (← isProp type) || (← isType selector) then continue
      let projected ← withLocalDeclD `witness type fun witness => do
        let body := abstractSelector body selector witness
        let predicate ← mkLambdaFVars #[witness] body
        let proof ← mkAppOptM ``Exists.intro #[some type, some predicate, some selector,
          some (mkAppN proof xs)]
        mkLambdaFVars xs proof
      let projected ← instantiateMVars projected
      let statement ← instantiateMVars (← inferType projected)
      if statement.hasMVar || projected.hasMVar then continue
      return some { source with statement := statement, proof? := some projected }
    return none

/-- Replace only selected sources and their observed specializations in the
focused export. The normal route still receives the original source array. -/
def encode (sources selected : Array Source) : MetaM (Array Source) := do
  unless vampire.irProofSelectorProjection.get (← getOptions) do return sources
  if selected.isEmpty then return sources
  let some goal := sources.find? (·.role == .negatedConjecture) | return sources
  let env ← getEnv
  let lctx ← getLCtx
  let candidate (source : Source) :=
    source.role == .axiom && source.proof?.isSome && eligible env lctx source.statement
  unless sources.any candidate do return sources
  let heads := selected.filterMap fun source => source.proof?.map (·.getAppFn)
  let names := selected.foldl (fun set source => set.insert source.name) ({} : Std.HashSet Name)
  let budget ← Export.SearchBudget.create 400
  let result ← budget.run do
    let mut result := sources
    let mut remaining := 8
    for (source, i) in sources.zipIdx do
      if remaining == 0 then break
      unless candidate source do continue
      let some proof := source.proof? | continue
      unless names.contains source.name || heads.any (fun head => match head with
        | .const name _ => (proof.find? (·.isConstOf name)).isSome
        | .fvar id => proof.containsFVar id
        | _ => false) do continue
      let some projected ← (try withNewMCtxDepth (project? source goal.statement) catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        pure none) | continue
      remaining := remaining - 1
      trace[vampire.routes] "focused projected proof selector: {source.name}: {projected.statement}"
      result := result.set! i projected
    return result
  return result.getD sources

end VampireHammer.IR.ProofSelectorProjection
