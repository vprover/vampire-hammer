import VampireHammer.Export.ProjectionEvidence
import Mathlib.Algebra.Group.Subgroup.Defs

open Lean Meta Elab Tactic VampireHammer.Export

set_option linter.unusedVariables false
set_option linter.unusedTactic false

elab "check_projection_evidence " function:term " proves " expected:term : tactic =>
  withMainContext do
    let f ← instantiateMVars (← Term.elabTerm function none)
    let expected ← Term.elabTerm expected none
    let some law ← ProjectionEvidence.injectivity? f
      | throwError "expected evidence for {f}"
    unless ← isDefEq law.type expected do throwError "unexpected law {law.type}"
    if law.proof.hasMVar || law.type.hasMVar then throwError "law has unresolved metavariables"
    Meta.check law.proof
    unless ← isDefEq (← inferType law.proof) law.type do throwError "law lacks a certificate"
    -- The exported type keeps the observed projection rather than an equivalent spelling.
    unless (law.type.find? (· == f)).isSome do throwError "law lost the observed function"

elab "check_no_projection_evidence " function:term : tactic =>
  withMainContext do
    let f ← instantiateMVars (← Term.elabTerm function none)
    if let some law ← ProjectionEvidence.injectivity? f then
      throwError "unexpected projection evidence {law.type}"

private structure Packet where
  header : Bool
  payload : Nat

private structure Encoding where
  encode : Packet → Nat
  alternate : Packet → Nat
  reflects : ∀ {p q}, encode p = encode q → p = q

example (bundle : Encoding) : True := by
  check_projection_evidence (Encoding.encode bundle) proves
    (∀ p q, bundle.encode p = bundle.encode q → p = q)
  check_no_projection_evidence (Encoding.alternate bundle)
  trivial

private structure LossyEncoding where
  encode : Packet → Bool
  meaningful : ∀ p : Packet, encode p = p.header

example (lossy : LossyEncoding) (unselected : Function.Injective lossy.encode) : True := by
  check_no_projection_evidence (LossyEncoding.encode lossy)
  trivial

example (dictionary : DFunLike Packet Nat (fun _ => Bool)) : True := by
  check_projection_evidence (@DFunLike.coe Packet Nat (fun _ => Bool) dictionary) proves
    (∀ p q, @DFunLike.coe Packet Nat (fun _ => Bool) dictionary p =
      @DFunLike.coe Packet Nat (fun _ => Bool) dictionary q → p = q)
  trivial

example {G : Type} [Group G] : True := by
  check_projection_evidence (@DFunLike.coe (G →* G) G (fun _ => G) _) proves
    (∀ p q : G →* G, (p : G → G) = (q : G → G) → p = q)
  check_projection_evidence (@SetLike.coe (Subgroup G) G _) proves
    (∀ p q : Subgroup G, (p : Set G) = (q : Set G) → p = q)
  trivial
