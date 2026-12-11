import VampireHammer.IR.Interpret
import VampireHammer.IR.Proof.Decode

/-!
# Validation of decoded proofs

Checks that a decoded proof fits its problem before replay relies on it:

* every input step restates its fact: the same IR formula up to bound
  variable names, `=` at `Prop` read as `↔`, the double negations Vampire
  drops when echoing input, and
  the reordering of `∧`, `∨`, `↔` and `=` it applies (notably in THF). Replay's
  input check proves the echoed statement from the fact;
* every step interprets to a type-correct Lean proposition, with the proof
  symbols bound to local hypotheses of their interpreted types and type
  parameters instantiated by local types.
-/

namespace VampireHammer.IR.Proof

open Lean Meta

/-- Run `k` with `n` local types `α₀ … αₙ₋₁ : Type`. -/
def withLocalTypes (n : Nat) (k : Array Expr → MetaM α) : MetaM α :=
  go 0 #[]
where
  go (i : Nat) (acc : Array Expr) : MetaM α :=
    if i < n then
      withLocalDeclD (Name.mkSimple s!"α{i}") (mkSort Level.one) fun α => go (i + 1) (acc.push α)
    else k acc
  termination_by n - i

/-- The Lean type of a proof symbol, quantified over its type parameters,
and the number of instance parameters after them: an erased instance
(`vampire.irEraseInstanceSorts`) that no argument of the symbol determines,
such as the `Monoid α` of a `MulAction(α, β)` argument when the `Group α` it
comes from is not an argument, is an implicit parameter of the symbol. -/
def proofSymbolType (sig : Signature) (decl : ConstDecl) : MetaM (Expr × Nat) :=
  withLocalTypes decl.tyParams fun αs => do
    let type ← instantiateMVars (← sig.interpTy αs decl.type)
    let mvars ← getMVarsNoDelayed type
    if mvars.isEmpty then return (← mkForallFVars αs type, 0)
    let types ← mvars.mapM fun m => do instantiateMVars (← m.getType)
    let decls := types.mapIdx fun i t =>
      (Name.mkSimple s!"inst{i}", BinderInfo.instImplicit, fun (_ : Array Expr) => pure t)
    withLocalDecls decls fun insts => do
      for (m, x) in mvars.zip insts do m.assign x
      return (← mkForallFVars (αs ++ insts) (← instantiateMVars type), insts.size)

/-- Run `k` with every proof symbol bound to a local hypothesis of its
interpreted type, and the signature updated to interpret it as that local. -/
def DecodedProof.withProofSymbols (proof : DecodedProof)
    (k : Signature → Array Expr → MetaM α) : MetaM α :=
  go 0 proof.sig #[]
where
  go (i : Nat) (sig : Signature) (locals : Array Expr) : MetaM α := do
    if h : i < proof.symbols.size then
      let symbol := proof.symbols[i]
      let decl := sig.consts[symbol.const]!
      let (type, instances) ← proofSymbolType sig decl
      withLocalDeclD (Name.mkSimple symbol.name) type fun x => do
        -- Its instance parameters are erased: filled by unification at each use.
        let value ← if instances == 0 then pure x else
          forallBoundedTelescope type (decl.tyParams + instances) fun xs _ =>
            mkLambdaFVars xs (mkAppN x xs)
        let decl := { decl with interp := some { value, erased := instances } }
        go (i + 1) { sig with consts := sig.consts.set! symbol.const decl } (locals.push x)
    else k sig locals
  termination_by proof.symbols.size - i

/-- Remove double negations, which Vampire drops when it echoes an input
formula (for example a negated conjecture `¬ ¬ φ`). -/
partial def dropDoubleNegations : Tm → Tm
  | .app (.builtin .not _) (.app (.builtin .not _) t) => dropDoubleNegations t
  | .app f a => .app (dropDoubleNegations f) (dropDoubleNegations a)
  | .lam ty b => .lam ty (dropDoubleNegations b)
  | t => t

/-- A normal form modulo the reorderings Vampire applies when it echoes an
input formula, notably in THF: `∧`/`∨` chains as sorted multisets of their
members, and the operands of `↔`/`=` in a fixed order. The order is by hash,
so it is the same for both sides of a comparison. -/
partial def commutativeNormal (t : Tm) : Tm :=
  match t.getAppFnArgs with
  | (.builtin .and tys, #[_, _]) => chain .and tys (members .and t)
  | (.builtin .or tys, #[_, _]) => chain .or tys (members .or t)
  | (.builtin b@(.iff) tys, #[x, y]) | (.builtin b@(.eq) tys, #[x, y]) =>
    let (x, y) := (commutativeNormal x, commutativeNormal y)
    let (x, y) := if hash x ≤ hash y then (x, y) else (y, x)
    Tm.mkAppN (.builtin b tys) #[x, y]
  | _ => match t with
    | .app f a => .app (commutativeNormal f) (commutativeNormal a)
    | .lam ty body => .lam ty (commutativeNormal body)
    | t => t
where
  members (op : Builtin) (t : Tm) : Array Tm :=
    match t.getAppFnArgs with
    | (.builtin b _, #[x, y]) => if b == op then members op x ++ members op y else #[t]
    | _ => #[t]
  chain (op : Builtin) (tys : List Ty) (ms : Array Tm) : Tm :=
    let ms := (ms.map commutativeNormal).qsort (fun a b => hash a < hash b)
    ms.pop.foldr (fun m acc => Tm.mkAppN (.builtin op tys) #[m, acc]) ms.back!

/-- Read `=` at `Prop` as `↔`: the first-order dialects print both as `<=>`. -/
partial def propEqAsIff : Tm → Tm
  | .builtin .eq [.prop] => .builtin .iff []
  | .app f a => .app (propEqAsIff f) (propEqAsIff a)
  | .lam ty b => .lam ty (propEqAsIff b)
  | t => t

/-- Check a decoded proof against the problem it proves. -/
def DecodedProof.validate (proof : DecodedProof) (problem : Problem) : MetaM Unit := do
  for step in proof.steps do
    let some i := step.fact? | continue
    let some fact := problem.facts[i]? | throwError "step {step.name} cites missing fact {i}"
    let normal := fun t => commutativeNormal (dropDoubleNegations (propEqAsIff t))
    unless step.tyParams.size == fact.tyParams.size && normal step.formula == normal fact.body do
      throwError "IR proof: input step {step.name} does not restate fact {fact.name}:\n\
        {repr step.formula}\nexpected\n{repr fact.body}"
  proof.withProofSymbols fun sig _ => do
    for step in proof.steps do
      withLocalTypes step.tyParams.size fun αs => do
        let e ← sig.interpTm αs #[] step.formula
        try Meta.check e catch ex =>
          throwError "IR proof: step {step.name} interprets to an ill-typed term: {ex.toMessageData}"
        unless ← isProp e do throwError "IR proof: step {step.name} is not a proposition: {e}"

end VampireHammer.IR.Proof
