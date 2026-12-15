import VampireHammer

/-! The search clock of a sequential `vampire` call (`IR/SearchClock`): the
time-sliced schedule of higher- and first-order renderings
(`vampire.routedSlices`) and the time held back for goal decomposition
(`vampire.decompositionReserve`).

The mock prover records each call's dialect, time limit and extensionality
mode, and answers at once: Timeout for a higher-order problem, Satisfiable
(an early end) for a first-order one. Its calls take only milliseconds, so
almost all of every slice is returned unspent. -/

open Lean

-- These checks use the remaining search time in milliseconds. An explicit
-- share, including the default value, always wins over the heuristic.
#eval show IO Unit from do
  let reserve := VampireHammer.IR.SearchClock.alternativeReserve
  let options : Lean.Options := {}
  let fixed := options.setBool `vampire.onlyFacts true
  unless reserve options 10000 == 3000 && reserve fixed 10000 == 5500 &&
      reserve fixed 4000 == 2200 && reserve fixed 3999 == 1199 &&
      reserve (fixed.set `vampire.irInstanceMode "monomorphize") 10000 == 3000 &&
      reserve (fixed.set `vampire.irAlternativeShare (0 : Nat)) 10000 == 0 &&
      reserve (fixed.set `vampire.irAlternativeShare (30 : Nat)) 10000 == 3000 do
    throw <| IO.userError "unexpected alternative search reserve"

elab "with_processors " processors:num tactic:tactic : tactic =>
  withOptions (VampireHammer.Export.Internal.Processors.withBudget · processors.getNat) <|
    Lean.Elab.Tactic.evalTactic tactic

def sliceLog : System.FilePath := "artifacts/vampire-slices.log"

def resetSliceLog : IO Unit := do
  IO.FS.createDirAll "artifacts"
  IO.FS.writeFile sliceLog ""

/-- The recorded calls as (dialect, deciseconds, mode). -/
def sliceCalls : IO (Array (String × Nat × String)) := do
  let lines := ((← IO.FS.readFile sliceLog).splitOn "\n").filter (· ≠ "")
  lines.toArray.mapM fun line => do
    let [dialect, limit, mode] := line.splitOn " "
      | throw <| IO.userError s!"unexpected call record: {line}"
    let some ds := (limit.replace "d" "").toNat?
      | throw <| IO.userError s!"unexpected time limit: {limit}"
    return (dialect, ds, mode)

/-- Each call has the dialect and mode expected and a time limit within
`[low, high]` deciseconds. -/
def expectCalls (expected : Array (String × Nat × Nat × String)) : IO Unit := do
  let calls ← sliceCalls
  unless calls.size == expected.size do
    throw <| IO.userError s!"expected {expected.size} calls, got {calls}"
  for (call, dialect, low, high, mode) in calls.zip expected do
    unless call.1 == dialect && low ≤ call.2.1 && call.2.1 ≤ high && call.2.2 == mode do
      throw <| IO.userError s!"unexpected call {call}; expected {dialect} {low}..{high}d {mode} in {calls}"

set_option vampire.executable "Tests/testdata/scripts/slice-recording-vampire.sh"
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.parallel false
set_option vampire.cache false
set_option vampire.timeLimit 10

/-! A higher-order problem with a first-order encoding gets three slices:
native HO for 20% (2 s), FO for 80% plus what HO left (almost 10 s), and,
because FO ended early (Satisfiable), HO again with extensionality by
abstraction and the rest. -/

-- Portfolio strategies decode their own flags. Put the retry strategy and
-- any explicit caller override in the values forced inside each worker.
#eval show IO Unit from do
  let options : Lean.Options := ({} : Lean.Options).setBool `vampire.use_portfolio true
  let forced (args : Array String) :=
    (args.findIdx? (· == "--forced_options")).bind fun i => args[i + 1]?
  let retry := VampireHammer.IR.replayArguments options .th0 true
  unless (forced retry).any (fun text => text.contains "func_ext=abstraction".toSlice) do
    throw <| IO.userError "the abstraction retry was not forced inside portfolio workers"
  let options := options.set `vampire.irOptions "--func_ext off"
  let plain := VampireHammer.IR.replayArguments options .th0 false
  let retry := VampireHammer.IR.replayArguments options .th0 true
  unless plain == retry && (forced retry).any (fun text => text.contains "func_ext=off".toSlice) do
    throw <| IO.userError "the explicit extensionality mode did not override the retry"

#eval resetSliceLog
example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g : Nat → Nat, P g) : P f := by
  fail_if_success vampire [h]
  exact h f
#eval expectCalls #[("ho", 20, 20, "plain"), ("fo", 95, 99, "plain"), ("ho", 95, 99, "abstraction")]

/-! Without slicing, the native rendering comes first and gets the whole
clock; the encoding gets what it left. -/

#eval resetSliceLog
set_option vampire.routedSlices false in
example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g : Nat → Nat, P g) : P f := by
  fail_if_success vampire [h]
  exact h f
#eval expectCalls #[("ho", 100, 100, "plain"), ("fo", 95, 99, "plain")]

/-! A goal the decomposition can split holds back 30% (3 s) from the main
attempt, whose renderings get 7 s and what the first left. The branches then
share what remains; the first gets half of it. A failed branch ends the
decomposition, so the second branch is not tried. -/

#eval resetSliceLog
example (p q : Nat → Prop) (a : Nat) (hp : ∀ x, p x) (hq : ∀ x, q x) : p a ∧ q a := by
  fail_if_success vampire [hp, hq]
  exact ⟨hp a, hq a⟩
#eval expectCalls #[("fo", 70, 70, "plain"), ("fo", 66, 70, "plain"),
  ("fo", 47, 50, "plain"), ("fo", 46, 50, "plain")]

-- A single processor still gets the sequential reserve with parallel enabled.
#eval resetSliceLog
set_option vampire.parallel true in
example (p q : Nat → Prop) (a : Nat) (hp : ∀ x, p x) (hq : ∀ x, q x) : p a ∧ q a := by
  with_processors 1 fail_if_success vampire [hp, hq]
  exact ⟨hp a, hq a⟩
#eval expectCalls #[("fo", 70, 70, "plain"), ("fo", 66, 70, "plain"),
  ("fo", 47, 50, "plain"), ("fo", 46, 50, "plain")]

/-! Without the reserve, the main attempt starts with the whole clock. -/

#eval resetSliceLog
set_option vampire.decompositionReserve 0 in
example (p q : Nat → Prop) (a : Nat) (hp : ∀ x, p x) (hq : ∀ x, q x) : p a ∧ q a := by
  fail_if_success vampire [hp, hq]
  exact ⟨hp a, hq a⟩
#eval do
  let calls ← sliceCalls
  unless calls[0]?.any (fun (call : String × Nat × String) => call.2.1 == 100) do
    throw <| IO.userError s!"expected the main attempt to start with 100d, got {calls}"

/-! In parallel mode (with more than one allocated processor), a goal the
decomposition can split races the main attempt from the start instead of
waiting for it to fail: both start with the whole clock. The main attempt's
renderings get 10 s; the decomposition's first branch gets half of its 10 s.
Every branch call is one of those. -/

#eval resetSliceLog
set_option vampire.parallel true in
example (p q : Nat → Prop) (a : Nat) (hp : ∀ x, p x) (hq : ∀ x, q x) : p a ∧ q a := by
  with_processors 4 fail_if_success vampire [hp, hq]
  exact ⟨hp a, hq a⟩
#eval do
  let calls ← sliceCalls
  let limits := calls.map fun (call : String × Nat × String) => call.2.1
  unless limits.contains 100 && limits.any (fun ds => 45 ≤ ds && ds ≤ 50) do
    throw <| IO.userError s!"expected a main attempt (100d) and a branch (about 50d), got {calls}"
  unless limits.all (fun ds => ds == 100 || (45 ≤ ds && ds ≤ 50) || ds ≥ 95) do
    throw <| IO.userError s!"unexpected time limits in {calls}"

/-! Without decomposition, the main attempt alone gets the whole clock. -/

#eval resetSliceLog
set_option vampire.parallel true in
set_option vampire.decomposeGoals false in
example (p q : Nat → Prop) (a : Nat) (hp : ∀ x, p x) (hq : ∀ x, q x) : p a ∧ q a := by
  fail_if_success vampire [hp, hq]
  exact ⟨hp a, hq a⟩
#eval do
  let calls ← sliceCalls
  unless !calls.isEmpty && calls.all (fun (call : String × Nat × String) => call.2.1 ≥ 95) do
    throw <| IO.userError s!"expected only main-attempt calls, got {calls}"

/-! In parallel mode the rendering schedule is unchanged: every rendering may
use the whole clock. -/

#eval resetSliceLog
set_option vampire.parallel true in
example (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : ∀ g : Nat → Nat, P g) : P f := by
  with_processors 4 fail_if_success vampire [h]
  exact h f
#eval do
  let calls ← sliceCalls
  unless calls.size == 2 && calls.all (·.2.1 == 100) do
    throw <| IO.userError s!"expected two racing calls of 100d, got {calls}"
