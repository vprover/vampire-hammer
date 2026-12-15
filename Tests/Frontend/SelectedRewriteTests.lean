import VampireHammer
import VampireHammer.Export.DirectProof

open Lean Meta VampireHammer
namespace SelectedRewriteTests

set_option vampire.onlyFacts true
set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.portfolioCores 1
set_option vampire.executable "/no-vampire-for-direct-proof-tests"

opaque wrap : Nat → Nat
opaque cap : Nat

-- Reverse the representation equation once to expose the map law.
example (f : Nat → Nat) (repr : wrap 0 = cap)
    (map : ∀ i, f (wrap i) = wrap (f i)) (neutral : f 0 = 0) : f cap = cap := by
  fail_if_success vampire only [map, neutral]
  fail_if_success vampire only [repr, map]
  vampire only [repr, map, neutral]

-- A selected equivalence rewrites inside the quantified side condition.
example (P Q R : Nat → Prop) (T : Prop) (rule : (∀ x, P x → Q x) → T)
    (eq : ∀ x, Q x ↔ R x) (h : ∀ x, P x → R x) : T := by
  fail_if_success vampire only [rule, h]
  fail_if_success vampire only [rule, eq]
  vampire only [rule, h, eq]

-- Applying the supplied lemma leaves the reflexive condition x = x.
example (x : Nat) (P : Prop) (step : x = x → P) : P := by
  fail_if_success vampire only []
  vampire only [step]

opaque recurFun : Nat → Nat
opaque increase : Nat → Nat

-- A looping rewrite must release the optional proof search so the
-- remaining routes can run. The omitted hypothesis is still unavailable.
set_option maxRecDepth 196 in
example (_step : ∀ n : Nat, recurFun n = recurFun (increase n)) (n : Nat)
    (h : recurFun n = 0) : recurFun n = 0 := by
  run_tac
    let lctx ← getLCtx
    let some h := lctx.findFromUserName? `h | throwError "expected target"
    let some step := lctx.findFromUserName? `_step | throwError "expected step"
    let f := (⟨⟨step.toExpr, step.type, .leaf "step"⟩, #[]⟩ : Lemma)
    if (← Export.Internal.proveWithoutTranslation? h.type #[f]).isSome then
      throwError "the omitted target was proved"
  exact h

-- Expose the applications of f before rewriting. The proof of a side
-- condition must come from the supplied facts.
namespace Planned
opaque f : Nat → Nat
opaque g : Nat → Nat
def twice (n : Nat) := f (f n)

example (h : ∀ n, f n = g n) (x : Nat) : twice x = g (g x) := by
  fail_if_success vampire only []
  vampire only [h]

example (P : Nat → Prop) (h : ∀ n, f n = g n) (x : Nat) (p : P (g (g x))) : P (twice x) := by
  fail_if_success vampire only [h]
  fail_if_success vampire only [p]
  fail_if_success set_option vampire.unfoldingPlan false in vampire only [p, h]
  vampire only [p, h]

example (P Q : Nat → Prop) (h : ∀ n, f n = g n) (x : Nat) (p : P (g (g x)))
    (step : ∀ n, P n → Q n) : Q (twice x) := by
  fail_if_success vampire only [step, h]
  fail_if_success vampire only [step, p]
  vampire only [p, h, step]

end Planned

end SelectedRewriteTests
