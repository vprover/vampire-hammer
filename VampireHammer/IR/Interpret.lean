import VampireHammer.IR.Basic

/-!
# Interpretation: IR → Lean `Expr`

Rebuilds the Lean meaning of IR types, terms and facts. Reification and
interpretation are designed so that interpreting a reified fact gives a
statement that is definitionally equal to the source; the frontend checks this
for every fact (`IR/Frontend.lean`).

Interpretation does not type-check application nodes itself. Use the IR
checker (`IR/Check.lean`) on terms of unknown origin, such as decoded prover
output, before interpreting them.
-/

namespace VampireHammer.IR

open Lean Meta

/-- Apply a declaration's interpretation to Lean type arguments. Universe
parameters are re-inferred by unifying the declared binder sorts with the
sorts of the arguments; a parameter that stays undetermined keeps its original
name. -/
def Interp.instantiate (interp : Interp) (args : Array Expr) (filled : Nat := 0) : MetaM Expr := do
  -- Erased instance arguments: the instance that synthesis finds from the
  -- local instances in scope (a fact's `[Group α]` binder, an earlier
  -- argument of a symbol), else a metavariable, which unification with the
  -- source statement (or a replayed proof) assigns.
  let fillErased (e : Expr) : MetaM Expr := do
    let mut e := e
    for _ in [:interp.erased - filled] do
      let .lam _ domain body _ := e
        | throwError "IR interpretation: {interp.value} lacks an erased instance parameter"
      let domain ← instantiateMVars domain
      let synthesized ← if domain.hasExprMVar || domain.hasLooseBVars then pure none else
        try synthInstance? domain catch _ => pure none
      if domain.hasLooseBVars then
        throwError "IR interpretation: erased instance parameter of {interp.value} over open type {domain}"
      e := body.instantiate1 (← match synthesized with
        | some inst => pure inst
        | none => mkFreshExprMVar domain)
    return e
  -- Head-β-reduce, so that a λ meaning (such as the encoding's
  -- `fun α β => α → β`) yields the plain type or term.
  if interp.levelParams.isEmpty then
    return ← fillErased (mkAppN interp.value args).headBeta
  let mvars ← interp.levelParams.mapM fun _ => mkFreshLevelMVar
  let value := interp.value.instantiateLevelParams interp.levelParams mvars
  let mut type ← inferType value
  for arg in args do
    let .forallE _ domain body _ ← whnfD type
      | throwError "IR interpretation: {interp.value} takes fewer than {args.size} type arguments"
    unless ← isDefEq domain (← inferType arg) do
      throwError "IR interpretation: type argument {arg} does not fit the sort {domain} of {interp.value}"
    type := body.instantiate1 arg
  for (param, level) in interp.levelParams.zip mvars do
    if let .mvar id := level then
      unless ← isLevelMVarAssigned id do
        assignLevelMVar id (.param param)
  fillErased (← instantiateMVars (mkAppN value args)).headBeta

/-- `@ite α c inst a b` with the `Decidable c` instance found by instance
synthesis, or the classical one. Reifying a source conditional and
interpreting it this way gives back the source term whenever its instance is
the synthesized one. -/
def synthesizedIte (α c a b : Expr) : MetaM Expr := do
  -- Instance variables in scope (a fact's `[DecidableEq α]` binder, opened as
  -- an ordinary local by interpretation) are local instances for this.
  let instances ← (← getLCtx).foldlM (init := #[]) fun acc decl => do
    if decl.isImplementationDetail then return acc
    return if (← isClass? decl.type).isSome then acc.push decl.toExpr else acc
  let inst ← match ← withNewLocalInstances instances 0 <|
      synthInstance? (mkApp (mkConst ``Decidable) c) with
    | some inst => pure inst
    | none => pure (mkApp (mkConst ``Classical.propDecidable) c)
  return mkApp5 (mkConst ``ite [← getLevel α]) α c inst a b

/-- How declared symbols are turned into Lean terms during interpretation.
Both functions receive the IR type arguments and their interpretations.
`ite α c a b` builds the conditional. -/
structure Resolver where
  tycon : Nat → List Ty → Array Expr → MetaM Expr
  const : Nat → List Ty → Array Expr → MetaM Expr
  ite : Expr → Expr → Expr → Expr → MetaM Expr := synthesizedIte
  /-- Whether `tycon` and `const` use their interpreted type arguments. A
  resolver for a monomorphic rendering looks symbols up by their IR type
  arguments only; interpreting those would require their own sorts, which are
  not rendered when they occur only as arguments (`α` in `List α`). -/
  typeArgs : Bool := true

/-- Interpret symbols by their declared Lean meaning. -/
def Signature.resolver (sig : Signature) : Resolver where
  tycon c _ args := do
    let some decl := sig.tycons[c]? | throwError "IR interpretation: unknown type constructor {c}"
    -- Arguments past the arity are erased instances, from annotations.
    decl.interp.instantiate args (args.size - decl.arity)
  const c _ args := do
    let some decl := sig.consts[c]? | throwError "IR interpretation: unknown constant {c}"
    let some interp := decl.interp
      | throwError "IR interpretation: the prover symbol {decl.name} has not been bound"
    interp.instantiate args

namespace Interpret

private def binderName (depth : Nat) : Name := Name.mkSimple s!"x{depth}"

mutual

/-- Interpret a type. `tyEnv[i]` is the Lean type standing for `Ty.var i`. -/
partial def interpTy (r : Resolver) (tyEnv : Array Expr) : Ty → MetaM Expr
  | .var i => match tyEnv[i]? with
    | some ty => pure ty
    | none => throwError "IR interpretation: type variable {i} is out of scope"
  | .prop => pure (.sort .zero)
  | .arrow d c => do
    let domain ← interpTy r tyEnv d
    -- The codomain is interpreted with the argument in scope: an erased
    -- instance there (`MulAction(α, β)` after `Group(α)`) is a metavariable
    -- that unification may assign in terms of it (`x.toMonoid`), making the
    -- arrow dependent. Without one, the arrow stays non-dependent.
    withLocalDeclD `a domain fun x => do mkForallFVars #[x] (← interpTy r tyEnv c)
  | .con c args => do
    r.tycon c args (← if r.typeArgs then args.toArray.mapM (interpTy r tyEnv) else pure #[])

/-- Interpret a term. `bound` holds the Lean fvars of the enclosing binders,
outermost first. -/
partial def interpTm (r : Resolver) (tyEnv : Array Expr) (bound : Array Expr) (t : Tm) :
    MetaM Expr := do
  let (head, args) := t.getAppFnArgs
  match head with
  | .builtin b tys =>
    if args.size < b.arity then
      return ← interpTm r tyEnv bound (Tm.etaBuiltin b tys args)
    let applied ← interpBuiltin r tyEnv bound b tys (args.extract 0 b.arity)
    let rest ← (args.extract b.arity args.size).mapM (interpTm r tyEnv bound)
    return mkAppN applied rest
  | _ =>
    let fn ← match head with
      | .bvar i => match bound[bound.size - 1 - i]? with
        | some x => pure x
        | none => throwError "IR interpretation: loose bound variable {i}"
      | .const c tys => do
        r.const c tys (← if r.typeArgs then tys.toArray.mapM (interpTy r tyEnv) else pure #[])
      | .lam ty body => do
        let domain ← interpTy r tyEnv ty
        withLocalDeclD (binderName bound.size) domain fun x => do
          mkLambdaFVars #[x] (← interpTm r tyEnv (bound.push x) body)
      | .app .. | .builtin .. => unreachable!
    let args ← args.mapM (interpTm r tyEnv bound)
    return mkAppN fn args |>.headBeta

partial def interpBuiltin (r : Resolver) (tyEnv bound : Array Expr) (b : Builtin)
    (tys : List Ty) (args : Array Tm) : MetaM Expr := do
  let arg (i : Nat) : MetaM Expr := interpTm r tyEnv bound args[i]!
  let ty : MetaM Expr := match tys with
    | [ty] => interpTy r tyEnv ty
    | _ => throwError "IR interpretation: built-in {repr b} expects one type argument"
  match b with
  | .true => pure (mkConst ``True)
  | .false => pure (mkConst ``False)
  | .not => return mkNot (← arg 0)
  | .and => return mkAnd (← arg 0) (← arg 1)
  | .or => return mkOr (← arg 0) (← arg 1)
  | .iff => return mkIff (← arg 0) (← arg 1)
  | .imp => return .forallE `h (← arg 0) (← arg 1) .default
  | .eq =>
    let ty ← ty
    return mkApp3 (mkConst ``Eq [← getLevel ty]) ty (← arg 0) (← arg 1)
  | .all =>
    let ty ← ty
    match args[0]! with
    | .lam _ body =>
      withLocalDeclD (binderName bound.size) ty fun x => do
        mkForallFVars #[x] (← interpTm r tyEnv (bound.push x) body)
    | p =>
      let p ← interpTm r tyEnv bound p
      withLocalDeclD (binderName bound.size) ty fun x => do
        mkForallFVars #[x] (mkApp p x).headBeta
  | .ex =>
    let ty ← ty
    return mkApp2 (mkConst ``Exists [← getLevel ty]) ty (← arg 0)
  | .ite => r.ite (← ty) (← arg 0) (← arg 1) (← arg 2)

end

/-- Interpret a type with the annotations of its instance-erased sorts
(`Annotations`): an annotated occurrence passes its interpreted instances to
`Resolver.tycon` after the type arguments; an occurrence without one (such
as a sort the annotations no longer line up with) is left to the resolver. -/
partial def interpAnnotatedTy (r : Resolver) (tyEnv : Array Expr) (annotations : Annotations)
    (ty : Ty) : MetaM Expr := do
  if annotations.isEmpty then return ← interpTy r tyEnv ty
  return (← (go #[] ty).run 0).1
where
  go (bound : Array Expr) : Ty → StateT Nat MetaM Expr
    | .arrow d c => do
      let domain ← go bound d
      withLocalDeclD `a domain fun x => do mkForallFVars #[x] (← go (bound.push x) c)
    | .con c args => do
      let i ← get
      let insts ← match annotations[i]? with
        | some (occurrence, insts) =>
          if occurrence == .con c args then
            set (i + 1)
            insts.toArray.mapM fun t => (interpTm r tyEnv bound t : MetaM Expr)
          else pure #[]
        | none => pure #[]
      let argExprs ← if r.typeArgs then args.toArray.mapM (go bound) else pure #[]
      r.tycon c args (argExprs ++ insts)
    | ty => interpTy r tyEnv ty

end Interpret

/-- The closed Lean statement of a fact, with its type parameters as leading
`∀` binders. -/
def Signature.interpFact (sig : Signature) (fact : Fact) : MetaM Expr := do
  go 0 #[]
where
  go (i : Nat) (tyEnv : Array Expr) : MetaM Expr := do
    if h : i < fact.tyParams.size then
      let (name, sort) := fact.tyParams[i]
      withLocalDeclD name sort fun α => do
        mkForallFVars #[α] (← go (i + 1) (tyEnv.push α))
    else
      Interpret.interpTm sig.resolver tyEnv #[] fact.body
  termination_by fact.tyParams.size - i

/-- Interpret a term under explicit type and term environments. -/
def Signature.interpTm (sig : Signature) (tyEnv : Array Expr := #[]) (bound : Array Expr := #[])
    (t : Tm) : MetaM Expr :=
  Interpret.interpTm sig.resolver tyEnv bound t

def Signature.interpTy (sig : Signature) (tyEnv : Array Expr := #[]) (ty : Ty) : MetaM Expr :=
  Interpret.interpTy sig.resolver tyEnv ty

end VampireHammer.IR
