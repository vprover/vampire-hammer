import VampireHammer
import VampireHammer.Export.BridgeLemmas
import VampireHammer.IR.Monomorphize

open Lean Meta Elab Tactic VampireHammer.IR

namespace ProofDirectedGroundingTests

-- Datatype support stays available even if it is implicit in the first
-- refutation. Choice over an input symbol can depend on deleted premises.
run_meta do
  let fact (name : Name) (role : Role) : Fact :=
    {name, role, body := .builtin .true [], statement := mkConst ``True}
  let goal := fact `goal .negatedConjecture
  let used := fact `used .axiom
  let law := fact `law .law
  let bridge := fact `bridge .bridge
  let noise := [`noise1, `noise2, `noise3, `noise4].toArray.map (fact · .axiom)
  let problem : Problem := {facts := #[goal, used, law, bridge] ++ noise}
  let input : Proof.Step := {name := "used", role := "axiom", formula := used.body, fact? := some 1}
  let proof : Proof.DecodedProof := {sig := {}, symbols := #[], steps := #[input]}
  let some reduced := problem.proofInputs? proof | throwError "expected a reduced input"
  unless reduced.facts.map (·.name) == #[`goal, `used, `law, `bridge] do
    throwError "proof-directed grounding removed datatype support or an input"
  let choice : Proof.Step :=
    {name := "choice", role := "plain", formula := used.body, inference? := some
      {rule := "Hilbertian_choice_axiom_instance", parents := #[], info :=
        #[.application "choice_axiom" #[.atom "existing_choice", .atom "p", .variable "X"]]}}
  unless (problem.proofInputs? {proof with steps := proof.steps.push choice}).isNone do
    throwError "proof-directed grounding ignored an implicit choice dependency"

private class Threshold (n : Nat) : Prop where
  lower : 2 ≤ n

private axiom reached : Nat → Prop
private axiom sufficient (n : Nat) : 2 ≤ n → reached n
private theorem selectedLower {n : Nat} [Threshold n] : 1 < n := Threshold.lower

run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n =>
  withLocalDecl `threshold .instImplicit (mkApp (mkConst ``Threshold) n) fun threshold => do
    let premises ← #[``sufficient, ``selectedLower].mapM fun name => do
      let info ← getConstInfo name
      let premise : VampireHammer.Premise.Premise := {
        proof := mkConst name
        statement := info.type
        origin := .hint name.toString
      }
      return premise
    let goal := mkApp (mkConst ``reached) n
    let facts ← VampireHammer.Export.BridgeLemmas.collect premises goal none false
    let some fact ← facts.findM? (fun fact => isDefEq fact.statement goal) |
      throwError "expected the selected lemma to instantiate using the ambient dictionary"
    Meta.check fact.proof
    unless fact.proof.containsFVar threshold.fvarId! do
      throwError "the bridge proof did not use the ambient dictionary"

axiom wrap {α : Type u} : α → α
axiom wrap_eq {α : Type u} (x : α) : wrap x = x
opaque unrelated : Nat → Prop
axiom noise0 : unrelated (wrap 0)
axiom noise1 : unrelated (wrap 1)
axiom noise2 : unrelated (wrap 2)
axiom noise3 : unrelated (wrap 3)

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.focusedSearch false
set_option vampire.directProof false
set_option vampire.decomposeGoals false
set_option vampire.timeLimit 5

private def checkGroundReplay (route : String) : TacticM Unit := do
  let saved ← getTraceState
  try
    withOptions (·.setBool `trace.vampire.routes true) do
      evalTactic (← `(tactic| vampire only [wrap_eq, noise0, noise1, noise2, noise3]))
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    unless messages.any (·.contains s!"/tf1/ground/{route}tf0 replayed successfully") do
      throwError "expected the {route}TF0 proof to replay after the TF1 refutation"
  finally
    setTraceState saved

example {α : Type u} (x : α) (m : Nat) : (wrap x, wrap m) = (x, m) := by
  run_tac checkGroundReplay "cited/"

set_option vampire.irProofDirectedGrounding false in
example {α : Type u} (x : α) (m : Nat) : (wrap x, wrap m) = (x, m) := by
  run_tac checkGroundReplay ""

set_option vampire.timeLimit 1 in
example {α : Type u} (_x : α) (_m : Nat) : True := by
  fail_if_success
    have : (wrap _x, wrap _m) ≠ (_x, _m) := by
      vampire only [wrap_eq, noise0, noise1, noise2, noise3]
  trivial

private def buildPrefix : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | n + 1, f => f 0 :: buildPrefix n (fun i => f (i + 1))

example (n : Nat) (f : Nat → Nat) :
    (buildPrefix (n + 1) f).tail = buildPrefix n (fun i => f (i + 1)) := by
  vampire only []

set_option vampire.timeLimit 1 in
example : True := by
  fail_if_success
    have : (buildPrefix 2 id).tail = [] := by vampire only []
  trivial

set_option vampire.timeLimit 1 in
set_option vampire.deferInhabitants false in
example {α : Type} (P : Prop) (_h : ∀ _ : α, P) (excluded : P) : P := by
  fail_if_success have : P := by vampire only [_h]
  vampire only [excluded]

set_option vampire.timeLimit 2 in
example {α : Type} (witness : Nonempty α) (P : Prop) (h : ∀ _ : α, P) (_excluded : P) : P := by
  fail_if_success have : P := by vampire only [h]
  vampire only [h, witness]

example {α : Type} (_a : α) (P : Prop) (h : ∀ _ : α, P) : P := by
  vampire only [h]

example {α : Type} (P : Prop) (h : ∀ _ : α, P)
    (selected : ∃ _a : α, True) (_excluded : Nonempty α) : P := by
  vampire only [(h (Classical.choose selected))]

end ProofDirectedGroundingTests
