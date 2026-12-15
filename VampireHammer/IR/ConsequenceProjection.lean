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

/-- Expose a selected existential hypothesis, including ones hidden in
definitions such as membership in an image. Keep the original assertion.
Only a proof already in scope supplies a witness. In particular there is
no assumption that the quantified sort is inhabited. -/
def witnesses (selected : Array Source) : MetaM (Array Source × Array Expr) :=
    withoutModifyingState <| withNewMCtxDepth do
  let mut witnesses := #[]
  let mut facts := #[]
  for source in selected[:min selected.size 16] do
    let some proof := source.proof? | continue
    if source.role != .axiom || !proof.isFVar || source.statement.isForall then continue
    if witnesses.size >= 4 || facts.size >= 8 then break
    let mut stack := #[(proof, false)]
    for _ in [:10] do
      let some (evidence, opened) := stack.back? | break
      stack := stack.pop
      if facts.size >= 8 then break
      let type ← inferType evidence
      let body ← whnf type
      if body.isAppOfArity ``Exists 2 && witnesses.size < 4 then
        let evidence ← mkExpectedTypeHint evidence body
        let witness ← mkAppM ``Classical.choose #[evidence]
        let specification ← mkAppM ``Classical.choose_spec #[evidence]
        if witness.hasMVar || specification.hasMVar then continue
        Meta.check witness
        Meta.check specification
        if !(← isProof witness) then witnesses := witnesses.push witness
        stack := stack.push (specification, true)
      else if opened && type.headBeta.isAppOfArity ``And 2 then
        let left ← mkAppM ``And.left #[evidence]
        let right ← mkAppM ``And.right #[evidence]
        stack := (stack.push (right, true)).push (left, true)
      else if opened && !type.hasMVar then
        Meta.check evidence
        facts := facts.push ({ name := source.name.appendAfter s!"_witness_{facts.size}"
                               statement := type.headBeta, proof? := some evidence } : Source)
  -- A single projection adds a choice term without connecting two facts.
  -- Let the ordinary existential encoding handle that case.
  if facts.size < 2 then return (#[], #[])
  return (facts, witnesses)

end VampireHammer.IR.ConsequenceProjection
