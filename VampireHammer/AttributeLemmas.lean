import VampireHammer.Lemma
import VampireHammer.Premise
import VampireHammer.Options
import VampireHammer.SourceNormalization
import Lean.Meta.Tactic.Grind.EMatchTheorem
import Lean.Meta.Tactic.Grind.Attr
import Lean.Meta.Tactic.Rewrites
import Lean.Meta.Tactic.Ext

open Lean Meta

register_option vampire.attributeLemmas : Bool := {
  defValue := true
  descr := "Select relevant simp and grind theorem instances for the TF0 problem"
}
register_option vampire.attributeLemmaLimit : Nat := {
  defValue := 24
  descr := "Maximum automatically selected simp/grind theorem instances"
}

register_option vampire.attributeLemmaRounds : Nat := {
  defValue := 2
  descr := "Bounded rounds of premise discovery at newly exposed terms (at most four)"
}
register_option vampire.rewriteIndexLemmas : Bool := {
  defValue := true
  descr := "Also select equations and equivalences from the whole environment whose side matches a problem term (the index of `rw?`), not only attributed ones"
}
register_option vampire.rewriteIndexLemmasPerTerm : Nat := {
  defValue := 6
  descr := "Maximum rewrite-index candidates tried per problem term, the ones sharing most symbols with the problem first"
}
register_option vampire.extLemmas : Bool := {
  defValue := true
  descr := "Select `@[ext]` theorems at the types of the problem's equations, instantiated at their sides"
}
register_option vampire.definitionLemmas : Bool := {
  defValue := false
  descr := "Include compiler-generated defining equations in bounded premise discovery"
}

namespace VampireHammer.AttributeLemmas

initialize registerTraceClass `vampire.premises

def labelPrefix := "attribute lemma "

private def logical (name : Name) : Bool :=
  #[`Eq, `HEq, `And, `Or, `Not, `Iff, `Exists, `True, `False].contains name

/-- Reject unrelated indexed candidates before full unification. Compare
reducible heads too, since the index canonicalizes notation and aliases. -/
def matchingHead (pattern anchor : Expr) : MetaM Bool := do
  let same (left right : Expr) : Bool :=
    match left.getAppFn, right.getAppFn with
    | .const left _, .const right _ => left == right
    | .fvar left, .fvar right => left == right
    | _, _ => false
  if same pattern anchor then return true
  let pattern ← withTransparency .reducible <| whnf pattern
  let anchor ← withTransparency .reducible <| whnf anchor
  return same pattern anchor

/-- The maximal applications in `e` with a constant head other than a
connective, outside type, proof and instance arguments (at most 64): the
terms that premise selection queries the indices with. -/
partial def anchors (e : Expr) (result : Array Expr := #[]) (includeEq : Bool := false) :
    MetaM (Array Expr) := do
  let mut result := result
  if result.size >= 64 then return result
  if !e.hasLooseBVars && e.isApp then
    if let .const name _ := e.getAppFn then
      if (!logical name || (includeEq && name == ``Eq)) && !result.contains e then
        result := result.push e
  match e with
  | .app .. =>
    -- Index maximal applications, not every curried prefix. Type, proof and
    -- instance arguments encode the elaborated implementation rather than
    -- the mathematical terms that should guide premise selection.
    let head := e.getAppFn
    unless head.isConst || head.isFVar do result ← anchors head result includeEq
    let mut functionType ← inferType head
    for argument in e.getAppArgs do
      let .forallE _ _ body binder ← whnf functionType | break
      functionType := body.instantiate1 argument
      if binder == .instImplicit then continue
      let type ← inferType argument
      if type.isSort && type != mkSort .zero then continue
      if ← isProp type then continue
      result ← anchors argument result includeEq
    return result
  | .forallE _ t b _ | .lam _ t b _ =>
    -- Search indexed theorems at symbolic binder arguments. Specialization
    -- closes any unresolved scalar arguments universally before accepting a
    -- fact, so these metavariables never escape into the selected proof.
    result ← anchors t result includeEq
    let argument ← mkFreshExprMVar t
    anchors (b.instantiate1 argument) result includeEq
  | .letE _ t v b _ =>
    result ← anchors t result includeEq
    result ← anchors v result includeEq
    anchors (b.instantiate1 v) result includeEq
  | .mdata _ b | .proj _ _ b => anchors b result includeEq
  | _ => return result

def domainHeads (expression : Expr) : MetaM (Std.HashSet Name) := do
  let names ← IO.mkRef ({} : Std.HashSet Name)
  let _ ← Meta.transform expression (pre := fun e => do
    let type ← withTransparency .default <| whnf (← inferType e)
    unless ← (pure (type.isSort || type.isForall) <||> isProp type <||>
        (do return (← isClass? type).isSome)) do
      if let .const name _ := type.getAppFn then names.modify (·.insert name)
    return .continue e)
  names.get

/-- Close leftover scalar/proof parameters universally. Types, instances,
functions and dependent data must have been determined by the matched term. -/
partial def closeParameters (parameters : Array Expr) (index : Nat)
    (proof : Expr) (locals : Array Expr := #[]) : MetaM (Option Expr) := do
  if index == parameters.size then
    let proof ← mkLambdaFVars locals (← instantiateMVars proof)
    if proof.hasMVar then return none
    return some proof
  let parameter ← instantiateMVars parameters[index]!
  unless parameter.isMVar do
    return ← closeParameters parameters (index + 1) proof locals
  let type ← instantiateMVars (← inferType parameter)
  if type.hasMVar then return none
  if (← isClass? type).isSome then
    let .some instanceProof ← trySynthInstance type | return none
    parameter.mvarId!.assign instanceProof
    return ← closeParameters parameters (index + 1) proof locals
  let reduced ← withTransparency .default <| whnf type
  if reduced.isSort then return none
  unless ← isProp type do
    if reduced.isForall || type.hasAnyFVar (fun id => locals.any (·.fvarId! == id)) then
      return none
  withLocalDeclD `vampireParameter type fun value => do
    parameter.mvarId!.assign value
    closeParameters parameters (index + 1) proof (locals.push value)

/-- The theorem `name` opened with metavariable parameters, and the patterns
of its index entry at `anchor` (a simp side, or its grind patterns), which
must unify with `anchor` for it to apply there. -/
private def candidatePatterns (name : Name) (anchor : Expr) (simpInverse? : Option Bool)
    (grindPatterns : Array Expr) : MetaM (Expr × Array Expr × Expr × Array Expr) := do
  let proof ← mkConstWithFreshMVarLevels name
  let (parameters, _, body) ← forallMetaTelescopeReducing (← inferType proof)
  let proof := mkAppN proof parameters
  let mut patterns := #[]
  if let some inverse := simpInverse? then
    let root := if let some (_, lhs, rhs) := body.eq? then
        if inverse then rhs else lhs
      else if let some (lhs, rhs) := body.iff? then
        if inverse then rhs else lhs
      else body
    -- The index canonicalizes reducible aliases. A theorem's source head
    -- can therefore differ from the indexed anchor's head; defeq matching
    -- below must decide applicability rather than a literal name check.
    if ← matchingHead root anchor then patterns := #[root]
  else
    let info ← getConstInfo name
    patterns := grindPatterns.map fun pattern =>
      (pattern.instantiateLevelParams info.levelParams proof.getAppFn.constLevels!).instantiateRev parameters
  return (proof, parameters, body, patterns)

/-- Whether the theorem `name` applies at `anchor`, as the indexes' own users
check it: its pattern unifies with `anchor` at reducible transparency. Then
the anchors of its conclusion there that the match determines, for the next
round of discovery; nothing else is computed. -/
private def matchedAnchors? (name : Name) (anchor : Expr) (simpInverse? : Option Bool)
    (grindPatterns : Array Expr) : MetaM (Option (Array Expr)) := do
  let saved ← saveState
  try
    let (_, _, body, patterns) ← candidatePatterns name anchor simpInverse? grindPatterns
    let patternState ← saveState
    for pattern in patterns do
      patternState.restore
      if ← withTransparency .reducible <| isDefEq pattern anchor then
        let found ← anchors (← instantiateMVars body)
        let found ← found.filterM fun t => return !(← instantiateMVars t).hasMVar
        let found ← found.mapM instantiateMVars
        saved.restore
        return some found
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

private def specialize (name : Name) (anchor : Expr) (simpInverse? : Option Bool)
    (grindPatterns : Array Expr) :
    MetaM (Option Lemma) := do
  let saved ← saveState
  try
    let (proof, parameters, _, patterns) ← candidatePatterns name anchor simpInverse? grindPatterns
    let patternState ← saveState
    for pattern in patterns do
      patternState.restore
      if ← withTransparency .reducible <| isDefEq pattern anchor then
        if let some proof ← closeParameters parameters 0 proof then
          let type ← inferType proof
          let lemma : Lemma := ⟨⟨proof, type, .leaf s!"{labelPrefix}{name}"⟩, #[]⟩
          let lemma ← lemma.preprocess
          let lemma ← SourceNormalization.normalizeLemma lemma
          saved.restore
          return some lemma
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- The constants of the problem's facts, to rank candidates by. -/
private def problemSymbols (lemmas : Array Lemma) : MetaM (Std.HashSet Name) := do
  let mut symbols : Std.HashSet Name := {}
  for lemma in lemmas do
    for c in (← instantiateMVars lemma.type).getUsedConstants do symbols := symbols.insert c
  return symbols

/-- The share of a theorem's constants that the problem mentions: a
MePo-style relevance score, between 0 and 1000. -/
private def relevance (symbols : Std.HashSet Name) (name : Name) : MetaM Nat := do
  let some info := (← getEnv).find? name | return 0
  let used := info.type.getUsedConstants
  if used.isEmpty then return 0
  return 1000 * (used.filter symbols.contains).size / used.size

/-- Whether the left-hand side of the equation or equivalence `name` uses
only constants of the problem. -/
private def sideWithin (symbols : Std.HashSet Name) (name : Name) : MetaM Bool := do
  let some info := (← getEnv).find? name | return false
  forallTelescopeReducing info.type fun _ body => do
    let lhs := if let some (_, lhs, _) := body.eq? then lhs
      else if let some (lhs, _) := body.iff? then lhs else body
    return lhs.getUsedConstants.all symbols.contains

/-- Candidates from the rewrite index of `rw?` (every equation and
equivalence of the environment, attributed or not, keyed by either side) for
`term`, the ones sharing most symbols with the problem first, at most `limit`. -/
private def rewriteCandidates (moduleRef : LazyDiscrTree.ModuleDiscrTreeRef (Name × Rewrites.RwDirection))
    (symbols : Std.HashSet Name) (term : Expr) (limit : Nat) :
    MetaM (Array (Name × Bool)) := do
  let found ← try Rewrites.rwFindDecls moduleRef term catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    pure #[]
  -- The index returns the most specific matches last; the very generic ones
  -- (`?a * ?b`) are numerous, so only a prefix of each end is ranked.
  let found := if found.size ≤ 256 then found else found.extract 0 128 ++ found.extract (found.size - 128) found.size
  let mut ranked : Array (Nat × Name × Bool) := #[]
  for (name, symm, priority) in found do
    if ranked.any (·.2.1 == name) then continue
    -- At least half of its constants must occur in the problem.
    let score ← relevance symbols name
    if score < 500 then continue
    -- Read backwards (the term matches the right-hand side), an equation must
    -- not introduce symbols: `m * n` is the right-hand side of many
    -- `lcm`/`gcd` facts that would rewrite it into unrelated terms.
    if symm && !(← sideWithin symbols name) then continue
    ranked := ranked.push (score * 4 + priority, name, symm)
  let sorted := ranked.qsort (fun a b => a.1 > b.1)
  return (sorted.extract 0 limit).map (·.2)

def usesRewriteIndex (options : Options) : Bool :=
  !vampire.onlyFacts.get options && vampire.attributeLemmas.get options &&
    vampire.attributeLemmaLimit.get options > 0 && vampire.rewriteIndexLemmas.get options &&
    vampire.rewriteIndexLemmasPerTerm.get options > 0

/-- Build the process-wide `rw?` index of imported theorems now, on the calling
thread, when the attribute collection will use it. Its first query builds it in
parallel pool tasks and waits for them. Raced workers run on dedicated threads
while the elaboration that waits for the race holds a pool thread, so under
`-j 1` a first query from a worker never returns; several workers would also
each build the index. A failure prevents launching workers that might query it. -/
def ensureRewriteIndex : MetaM Bool := do
  unless usesRewriteIndex (← getOptions) do return true
  try
    -- Only the imported tree is shared. Scanning this file's declarations
    -- here would build a local tree that we immediately discard.
    let moduleRef : LazyDiscrTree.ModuleDiscrTreeRef (Name × Rewrites.RwDirection) :=
      { ref := ← IO.mkRef {} }
    trace[vampire.premises] "preparing the imported rewrite index before goal decomposition"
    discard <| Rewrites.rwFindDecls moduleRef (mkConst ``True)
    return true
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return false

/-- Warm the rewrite index on the calling thread, if it is enabled. -/
def warmRewriteIndex : MetaM Unit := do
  discard <| ensureRewriteIndex

/-- The equations `a = b` in `e` outside binders, with their type. -/
private def equations (e : Expr) : Array (Expr × Expr × Expr) := Id.run do
  let mut found := #[]
  let mut stack := [e]
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    if let some (type, a, b) := e.eq? then
      if !e.hasLooseBVars && !e.hasMVar && !found.any (·.2 == (a, b)) then
        found := found.push (type, a, b)
    match e with
    | .app f a => stack := f :: a :: stack
    | .forallE _ d b _ | .lam _ d b _ => stack := d :: b :: stack
    | .mdata _ e => stack := e :: stack
    | _ => pure ()
  return found

/-- `@[ext]` theorems at the types of the equations of the facts (the goal's
included), instantiated at both sides: `(∀ x, x ∈ s ↔ x ∈ t) → s = t` for
`s = t` at `Set α`. The prover then reduces an equation of the type to its
components, as `ext` does. At most `limit`. -/
def extLemmas (lemmas : Array Lemma) (limit : Nat := 8) : MetaM (Array Lemma) := do
  unless vampire.extLemmas.get (← getOptions) do return #[]
  let mut result := #[]
  let mut seen : Array (Expr × Expr) := #[]
  for lemma in lemmas do
    for (type, a, b) in equations (← instantiateMVars lemma.type) do
      if result.size ≥ limit then return result
      if seen.contains (a, b) then continue
      seen := seen.push (a, b)
      if ← isProp type then continue
      for thm in (← try Ext.getExtTheorems type catch _ => pure #[]).extract 0 2 do
        let saved ← saveState
        try
          let proof ← mkConstWithFreshMVarLevels thm.declName
          let (parameters, _, body) ← forallMetaTelescopeReducing (← inferType proof)
          unless ← isDefEq body (← mkEq a b) do saved.restore; continue
          let some proof ← closeParameters parameters 0 (mkAppN proof parameters)
            | saved.restore; continue
          let instance_ : Lemma :=
            ⟨⟨proof, ← inferType proof, .leaf s!"{labelPrefix}{thm.declName}"⟩, #[]⟩
          let instance_ ← SourceNormalization.normalizeLemma (← instance_.preprocess)
          saved.restore
          unless result.any (·.type == instance_.type) do
            trace[vampire.premises] "Selected ext theorem {thm.declName} for {a} = {b}"
            result := result.push instance_
        catch _ => saved.restore
  return result

/-- The theorem `name` as a polymorphic fact: its constant over fresh universe
names, as a requested polymorphic premise is exported. -/
def polymorphicLemma? (name : Name) : MetaM (Option Lemma) := do
  let some info := (← getEnv).find? name | return none
  -- Theorems and axioms (an `@[simp] axiom` is a fact like any other).
  unless info matches .thmInfo _ | .axiomInfo _ do return none
  let fresh := Premise.freshLevelNames info.levelParams
  let levels := fresh.toList.map Level.param
  let lemma : Lemma := ⟨⟨.const name levels, info.type.instantiateLevelParams info.levelParams levels,
    .leaf s!"{labelPrefix}{name}"⟩, fresh⟩
  try
    return some (← SourceNormalization.normalizeLemma (← lemma.preprocess))
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none

/-- Theorems from the `simp`, `grind` and `rw?` indexes at the problem's
terms (`anchors`), in bounded rounds. With `polymorphic` export a theorem that
matches is taken as itself (`polymorphicLemma?`), once; otherwise as its
instance at the term (`specialize`). -/
private def collectInstances (lemmas : Array Lemma) (exclude? : Option Name)
    (polymorphic : Bool) : MetaM (Array Lemma) := do
  let options ← getOptions
  unless vampire.attributeLemmas.get options do return #[]
  let limit := vampire.attributeLemmaLimit.get options
  if limit == 0 then return #[]
  -- The source datatypes are only needed to vet a matched candidate, which
  -- most problems never produce; compute them on first use.
  let mut knownDomains? : Option (Std.HashSet Name) := none
  let simpTheorems ← simpExtension.getTheorems
  let grindTheorems ← match ← Grind.getExtension? `grind with
    | some extension => extension.getEMatchTheorems
    | none => pure {}
  let perTerm := vampire.rewriteIndexLemmasPerTerm.get options
  let mut needsModuleTree := usesRewriteIndex options
  let mut moduleRef? := none
  let mut symbols ← problemSymbols lemmas
  let mut result : Array Lemma := #[]
  let mut seen : Std.HashSet (Name × Expr) := {}
  -- Polymorphic export: the theorems selected so far, each exported once.
  let mut selected : Std.HashSet Name := {}
  let mut frontier := lemmas
  -- Anchors of the conclusions of matched theorems, for the next round.
  let mut frontierAnchors : Array Expr := #[]
  let mut searched : Std.HashSet Expr := {}
  let rounds := min 4 (max 1 (vampire.attributeLemmaRounds.get options))
  for round in [:rounds] do
    let mut terms := frontierAnchors
    for lemma in frontier do
      let sourceType ← instantiateMVars (← inferType lemma.proof)
      terms ← anchors sourceType terms
      terms ← anchors lemma.type terms
    let mut attempts := 0
    let mut next := #[]
    let mut nextAnchors := #[]
    for term in terms do
      if searched.contains term then continue
      searched := searched.insert term
      let mut names : Array (Name × Option Bool × Array Expr) := #[]
      for thm in (← simpTheorems.pre.getMatch term) ++ (← simpTheorems.post.getMatch term) do
        if simpTheorems.erased.contains thm.origin then continue
        if let .decl name _ inverse := thm.origin then names := names.push (name, some inverse, #[])
      if let some (theorems, _) := grindTheorems.retrieve? term.getAppFn.constName! then
        for thm in theorems do
          if grindTheorems.isErased thm.origin then continue
          if let .decl name := thm.origin then names := names.push (name, none, thm.patterns.toArray)
      -- The rewrite index: equations of the whole environment whose side
      -- matches the term, attributed or not (`mul_assoc` at matrices,
      -- `mem_foo_iff` of a project definition), the most relevant first.
      -- Only at the problem's own terms (with a free variable): a closed term
      -- such as `0` is a side of a great many unrelated equations.
      if term.hasFVar then
        if needsModuleTree then
          needsModuleTree := false
          moduleRef? ← try some <$> Rewrites.createModuleTreeRef catch error =>
            if error.isInterrupt || error.isRuntime then throw error
            pure none
        if let some moduleRef := moduleRef? then
          for (name, symm) in ← rewriteCandidates moduleRef symbols term perTerm do
            unless names.any (·.1 == name) do names := names.push (name, some symm, #[])
      if vampire.definitionLemmas.get options then
        if let some (.defnInfo _) := (← getEnv).find? term.getAppFn.constName! then
          if let some equations ← getEqnsFor? term.getAppFn.constName! then
            for equation in equations do names := names.push (equation, some false, #[])
      let mut termAttempts := 0
      for (name, inverse?, grindPatterns) in names do
        if exclude? == some name || seen.contains (name, term) then continue
        if polymorphic && selected.contains name then continue
        if result.size >= limit then return result
        if attempts >= 192 then break
        -- Coarse grind buckets for common predicates can contain hundreds of
        -- candidates. They must not consume the budget for every later term.
        if termAttempts >= 16 + perTerm then break
        attempts := attempts + 1
        termAttempts := termAttempts + 1
        -- Polymorphic export needs only the match: the theorem itself is the
        -- fact, which the prover instantiates. Monomorphic export needs the
        -- instance at the term, its parameters closed.
        let (lemma?, found) ← if polymorphic then
            match ← matchedAnchors? name term inverse? grindPatterns with
            | some found => pure ((← polymorphicLemma? name), found)
            | none => pure (none, #[])
          else pure ((← specialize name term inverse? grindPatterns), #[])
        let some lemma := lemma? | continue
        seen := seen.insert (name, term)
        -- Do not introduce additional datatype theories incidentally. Their
        -- inhabitation and interpretation were not part of the source problem.
        let knownDomains ← match knownDomains? with
          | some known => pure known
          | none => do
            let mut known : Std.HashSet Name := {}
            for source in lemmas do
              for name in (← domainHeads source.type).toArray do
                known := known.insert name
            pure known
        knownDomains? := some knownDomains
        unless (← domainHeads lemma.type).toArray.all knownDomains.contains do continue
        unless result.any (·.type == lemma.type) do
          trace[vampire.premises] "Selected {name} for {term}"
          result := result.push lemma
          if polymorphic then
            selected := selected.insert name
            nextAnchors := nextAnchors ++ found
          else next := next.push lemma
    -- Lowering can expose operations hidden behind a higher-order wrapper.
    -- Retain the original first round and discover from these operations and
    -- selected theorem conclusions only in subsequent bounded rounds.
    -- Only a following round consumes `next`.
    if round + 1 == rounds then break
    if round == 0 then
      for lemma in lemmas do
        let normalized ← SourceNormalization.normalizeLemma lemma
        if normalized.type != lemma.type then next := next.push normalized
    if next.isEmpty && nextAnchors.isEmpty then break
    for c in (← problemSymbols next).toArray do symbols := symbols.insert c
    for t in nextAnchors do
      for c in t.getUsedConstants do symbols := symbols.insert c
    frontier := next
    frontierAnchors := nextAnchors
  return result

/-- Consult attribute indexes without scanning the environment or loading
whole namespaces, at the problem's terms, for a bounded set of theorems.
Polymorphic export (`irInstanceMode` "equations") takes a theorem that
matched as itself, exported once, and the prover instantiates it wherever it
applies; only monomorphic export needs it specialized at the term it matched. -/
def collect (lemmas : Array Lemma) (exclude? : Option Name := none) : MetaM (Array Lemma) := do
  let polymorphic := vampire.irInstanceMode.get (← getOptions) != "monomorphize"
  collectInstances lemmas exclude? polymorphic

end VampireHammer.AttributeLemmas
