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

-- Both sorts may be empty. A proof lost by deleting the map binder
-- at TF1 can be recovered with the projection at its ground instance.
private opaque marker (_ : Type) : Prop
example {α β : Type} (h : marker α)
    (step : ∀ {A B : Type}, marker A → (B → A) → marker B) : marker (α × β) := by
  vampire only [h, step]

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

-- The retry can use only a bounded part of the outer clock, after the
-- focused slice settles. Equal decisecond allocations cannot justify it.
run_meta do
  let clock : SearchClock := ⟨some (← IO.mkRef 2200)⟩
  clock.slice 1000 fun focus => focus.charge 1000
  unless (← clock.focusedGroundRetryCap 290) == some 300 do
    throwError "expected one quarter of the remaining outer search time"
  unless (← clock.focusedGroundRetryCap 300).isNone do
    throwError "an equal decisecond limit should decline the ground retry"
  clock.slice 300 fun retry => retry.charge 200
  unless (← clock.available) == some 1000 do
    throwError "the outer clock did not charge the grounded retry"

private def checkFocusedGroundRetry (retry : Bool) : TacticM Unit := do
  let saved ← getTraceState
  try
    let options := if retry then "--random_seed 1700" else "--random_seed 1701"
    withOptions (fun opts => vampire.irOptions.set (opts.setBool `trace.vampire.routes true) options) do
      evalTactic (← `(tactic| vampire only [wrap_eq, noise0, noise1, noise2, noise3]))
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    let verdict := if retry then "Timeout" else "GaveUp"
    unless messages.any (fun m => m.contains "/tf1/ground/tf0".toSlice &&
        m.contains s!"SZS status {verdict}".toSlice) do
      throwError "expected the short focused ground search to finish with {verdict}"
    if messages.any (·.contains "/ground/outer-retry/tf0 replayed successfully") != retry then
      throwError "the outer ground retry should replay after Timeout only"
    if messages.any (·.contains "retrying the same input with") != retry then
      throwError "the outer ground retry should be admitted after Timeout only"
  finally
    setTraceState saved

section FocusedGroundRetry

set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh"
set_option vampire.focusedSearch true
set_option vampire.irStagedExport false
set_option vampire.irProofDirectedGrounding false
set_option vampire.timeLimit 3

example {α : Type u} (x : α) (m : Nat) : (wrap x, wrap m) = (x, m) := by
  run_tac checkFocusedGroundRetry true

example {α : Type u} (x : α) (m : Nat) : (wrap x, wrap m) = (x, m) := by
  run_tac checkFocusedGroundRetry false

end FocusedGroundRetry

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

universe v

private inductive LevelSample : Type u where
  | mk (value : Nat)

@[irreducible] private def levelLift.{r,s} (a : LevelSample.{s}) : LevelSample.{max r s} :=
  match a with | .mk n => .mk n

private theorem levelLift_id' (a : LevelSample.{max u v}) : levelLift.{u,max u v} a = a := by
  unfold levelLift
  cases a
  rfl

-- The observed lift determines a universe that occurs only inside `max`
-- in the selected theorem. Its instance must share the goal's IR sort.
set_option vampire.irAlignDefinitions false in
set_option vampire.unfoldMode "plan" in
set_option vampire.timeLimit 2 in
example (a : LevelSample.{u}) : levelLift.{u,u} a = a := by
  fail_if_success have : levelLift.{u,u} a = a := by vampire only []
  vampire only [levelLift_id']


namespace Staged

opaque a : (n : Nat) → Fin n → Prop
opaque b : (n : Nat) → Fin n → Prop
opaque c : (n : Nat) → Fin n → Prop
opaque reached : Prop
axiom x : Fin 1
axiom start : a 1 x
axiom ab (n : Nat) (y : Fin n) : a n y → b n y
axiom bc (n : Nat) (y : Fin n) : b n y → c n y
axiom finish (n : Nat) (y : Fin n) : c n y → reached

private def expectRoutes (tactic : Syntax) (expected : Array String) (absent : Array String := #[]) :
    TacticM Unit := do
  let saved ← getTraceState
  try
    withOptions (·.setBool `trace.vampire.routes true) (evalTactic tactic)
    let messages ← (← getTraces).toArray.mapM (·.msg.toString)
    let mut next := 0
    for message in messages do
      if absent.any (message.contains ·) then throwError "unexpected route: {message}"
      if let some fragment := expected[next]? then
        if message.contains fragment then next := next + 1
    unless next == expected.size do throwError "missing staged route after {expected.extract 0 next}"
  finally
    setTraceState saved

opaque accepts {α : Type u} [Inhabited α] : (α → α) → Prop
axiom accepts_all {α : Type u} [Inhabited α] (f : α → α) : accepts f

-- The unused wrap_eq keeps the problem polymorphic while accepts_all
-- specializes at f. After a native timeout, both the first-order query
-- and its cited ground input must be refuted by the real solver.
set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh" in
set_option vampire.focusedSearch true in
set_option vampire.irOptions "--random_seed 1703" in
example {α : Type u} [Inhabited α] (f : α → α) : accepts f := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [accepts_all, wrap_eq]))
      #["focused route/th1 failed during search: vampire: Vampire did not find a proof (th1, SZS status Timeout)",
        "focused specialized route/tf1/ground/cited/tf0 replayed successfully"] #["wide route"]

-- Disabling the retry leaves the full focused second for native TH1.
set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh" in
set_option vampire.focusedSearch true in
set_option vampire.irFocusedSpecialization false in
set_option vampire.irOptions "--random_seed 1704" in
example {α : Type u} [Inhabited α] (f : α → α) : accepts f := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [accepts_all, wrap_eq]))
      #["focused route/th1 received"] #["focused specialized route", "wide route"]

-- A costly export has already had the reduced route. Do not collect its
-- premises yet again when the regular focused search times out.
set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh" in
set_option vampire.focusedSearch true in
set_option vampire.irStagedExportHeartbeats 1 in
set_option vampire.irOptions "--random_seed 1705" in
example {α : Type u} [Inhabited α] (f : α → α) : accepts f := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [accepts_all, wrap_eq]))
      #["focused base route", "focused route/th1 failed during search", "wide route"]
      #["focused specialized route"]

section ModelRetry

axiom tag {α : Type} [Inhabited α] : α → α

set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh"
set_option vampire.focusedSearch true
set_option vampire.irOptions "--random_seed 1707"

example (rule : ∀ {α : Type} [Inhabited α] (a : α), tag a = a)
    {α : Type} [Inhabited α] (n : α) : tag n = n := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["focused route/tf1 failed during search", "focused model specialization/tf0 replayed successfully"]
      #["wide route"]

-- Force the initial checkpoint to expire before the rich TF1 query.
set_option vampire.irStagedExportHeartbeats 1 in
example (rule : ∀ {α : Type} [Inhabited α] (a : α), tag a = a)
    {α : Type} [Inhabited α] (n : α) : tag n = n := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["focused route/tf1 failed during search", "focused compact route/tf0 replayed successfully"]
      #["wide route"]

set_option vampire.irFocusedSpecialization false in
example (rule : ∀ {α : Type} [Inhabited α] (a : α), tag a = a)
    {α : Type} [Inhabited α] (n : α) : tag n = n := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["wide route"] #["focused model specialization"]

end ModelRetry

section PlanRetry

private opaque shift : Nat → Nat
private def stepOnce (x : Nat) := shift x

set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh"
set_option vampire.focusedSearch true
set_option vampire.irOptions "--random_seed 1706"

example (a b : Nat) (h : shift a = b) : stepOnce a = b := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["focused route/tf0 failed during search", "unfolding plan route/tf0 replayed successfully"]
      #["wide route"]

set_option vampire.irPlanRetry false in
example (a b : Nat) (h : shift a = b) : stepOnce a = b := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*])) #["wide route"] #["unfolding plan route"]

set_option vampire.unfoldMode "grind" in
example (a b : Nat) (h : shift a = b) : stepOnce a = b := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*])) #["wide route"] #["unfolding plan route"]

end PlanRetry

-- The two-pass setting leaves the earlier rule unspecialized. The completed
-- focused export gets a model, then its checked c-at-x fact seeds refinement.
set_option vampire.focusedSearch true in
set_option vampire.irGroundingMode "current" in
example : reached := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [finish, bc, ab, start]))
      #["focused route/tf0 failed during search: vampire: Vampire did not find a proof (tf0, SZS status Satisfiable)",
        "focused targeted route/tf0 replayed successfully"] #["focused base route"]

-- A refutation can arrive with less than 100 ms remaining in the initial
-- 200 ms search. The ground proof must still be able to start.
set_option vampire.executable "Tests/testdata/scripts/focused-ground-timeout-vampire.sh" in
set_option vampire.focusedSearch true in
set_option vampire.irStagedExportHeartbeats 1 in
set_option vampire.irOptions "--random_seed 1702" in
example {α : Type u} (x : α) (m : Nat) : (wrap x, wrap m) = (x, m) := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [wrap_eq, noise0, noise1, noise2, noise3]))
      #["focused base route/tf1/ground/tf0 replayed successfully"] #["focused targeted route"]

set_option vampire.focusedSearch true in
set_option vampire.irStagedExportHeartbeats 1 in
set_option vampire.timeLimit 2 in
example (_excluded : c 1 x) : True := by
  fail_if_success have : reached := by vampire only [finish]
  trivial

structure Wrap where
  value : Nat

def peel (x : Wrap) : Nat := x.value
def put (x : Nat) : Wrap := ⟨x⟩

-- A local checkpoint triggers base search, then the original rich wide
-- route recovers the inverse needed by the selected premise. Planned
-- normalization would already compute the projection before this retry.
set_option vampire.unfoldMode "grind" in
set_option vampire.focusedSearch true in
set_option vampire.irStagedExportHeartbeats 1 in
set_option vampire.rewriteIndexLemmas false in
example (P : Nat → Prop) (x : Nat) (h : P (peel (put x))) : P x := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["focused base route/tf0 failed during search", "focused route/tf0 failed during search",
        "wide route 1/tf0 replayed successfully"]

set_option vampire.focusedSearch true in
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  run_tac do
    expectRoutes (← `(tactic| vampire only [*]))
      #["focused route/tf0 replayed successfully"] #["focused base route", "focused targeted route"]

end Staged

end ProofDirectedGroundingTests
