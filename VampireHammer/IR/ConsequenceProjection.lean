import VampireHammer.IR.Instances

/-! Recover independent conjuncts of existential premises the IR cannot expose. -/

namespace VampireHammer.IR.ConsequenceProjection

open Lean Meta

private def binderLimit : Nat := 12

def eligible (source : Source) : Bool :=
  source.role == .axiom && source.proof?.isSome && go source.statement binderLimit
where
  go (e : Expr) (remaining : Nat) : Bool :=
    match e.consumeMData with
    | .forallE _ _ body _ =>
      match remaining with
      | 0 => false
      | n + 1 => go body n
    | body => body.isAppOfArity ``Exists 2

/-- Look only at the conclusion of the leading quantifier and implication
prefix. An existential reified structurally already exposes its conjuncts. -/
partial def opaqueConclusion (sig : Signature) (body : Tm) : Bool :=
  match body.getAppFnArgs with
  | (.builtin .all _, #[.lam _ body]) => opaqueConclusion sig body
  | (.builtin .imp _, #[_, body]) => opaqueConclusion sig body
  | (.const id _, _) => sig.consts[id]?.any fun decl =>
    decl.opaqueApplication && decl.interp.any fun interp =>
      (conclusion interp.value).isAppOfArity ``Exists 2
  | _ => false
where
  conclusion (value : Expr) : Expr :=
    match value.consumeMData with
    | .lam _ _ body _ => conclusion body
    | body => body

private def parts (proof : Expr) (witness : FVarId) (depth : Nat) : MetaM (Array Expr) := do
  let type ← inferType proof
  if !type.containsFVar witness then return #[proof]
  let depth + 1 := depth | return #[]
  unless type.isAppOfArity ``And 2 do return #[]
  return (← parts (← mkAppM ``And.left #[proof]) witness depth) ++
    (← parts (← mkAppM ``And.right #[proof]) witness depth)

/-- From `∀ xs, ∃ a, P a ∧ Q`, derive `∀ xs, Q` only if `Q` is independent
of `a`. The witness is scoped inside `Exists.elim`; no inhabited type or
discharged hypothesis is required. -/
def derive (source : Source) : MetaM (Array Source) := do
  let some proof := source.proof? | return #[]
  forallBoundedTelescope source.statement binderLimit fun parameters body => do
    unless body.isAppOfArity ``Exists 2 do return #[]
    let #[domain, predicate] := body.getAppArgs | return #[]
    withLocalDeclD `witness domain fun witness => do
      let hypothesisType := (mkApp predicate witness).headBeta
      unless hypothesisType.isAppOfArity ``And 2 do return #[]
      withLocalDeclD `conjuncts hypothesisType fun hypothesis => do
        let projected ← parts hypothesis witness.fvarId! 3
        projected.mapIdxM fun i value => do
          let close ← mkLambdaFVars #[witness, hypothesis] value
          let value ← mkAppM ``Exists.elim #[mkAppN proof parameters, close]
          let proof ← mkLambdaFVars parameters value
          let statement ← inferType proof
          return { source with
            name := source.name.appendAfter s!"_exists_conjunct_{i}"
            statement := statement
            proof? := some proof }

end VampireHammer.IR.ConsequenceProjection
