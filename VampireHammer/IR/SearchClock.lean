import Lean
import VampireHammer.Options

/-!
# The search clock of one `vampire` call

`vampire.timeLimit` is the Vampire search time of the whole call, in
sequential mode. The clock holds it in milliseconds and is shared by every
search of the call: the focused route, the renderings of the wide route,
the refutation with assumed inhabitants and the branches of a decomposed
goal. Each Vampire run is charged its measured duration.

`SearchClock.slice` allots part of the clock to a phase. What the phase leaves
unspent goes back to the clock, so later phases get it (the routed slices of
`refuteAttempts`, the decomposition reserve of `proveMainGoal`).
-/

namespace VampireHammer.IR

open Lean

/-- A Vampire search allowance in milliseconds, or none (`vampire.timeLimit`
0) for an unlimited one. -/
structure SearchClock where
  remaining? : Option (IO.Ref Nat)

namespace SearchClock

/-- A search shorter than this is not started. -/
def minSearchMs : Nat := 100

/-- On fixed-premise problems a monomorphic retry is often the first
rendering that exposes the relevant instance. Let it start early enough
to reconstruct its proof. Preserve explicit shares and short searches. -/
def alternativeReserve (options : Options) (available : Nat) : Nat :=
  let share := if vampire.onlyFacts.get options && vampire.irInstanceMode.get options == "equations" &&
      !options.contains `vampire.irAlternativeShare && available ≥ 4000 then
    55 else vampire.irAlternativeShare.get options
  available * min 100 share / 100

def unlimited : SearchClock := ⟨none⟩

instance : Inhabited SearchClock := ⟨unlimited⟩

/-- The clock of one call: `vampire.timeLimit` seconds, or unlimited for 0. -/
def create (options : Options) : BaseIO SearchClock := do
  let limit := vampire.timeLimit.get options
  if limit == 0 then return unlimited
  return ⟨some (← IO.mkRef (limit * 1000))⟩

def finite (clock : SearchClock) : Bool := clock.remaining?.isSome

/-- Milliseconds left, or none if unlimited. -/
def available (clock : SearchClock) : BaseIO (Option Nat) :=
  match clock.remaining? with
  | none => pure none
  | some ref => some <$> ref.get

/-- Whether a search may still start. -/
def canSearch (clock : SearchClock) : BaseIO Bool := do
  return (← clock.available).all (· ≥ minSearchMs)

/-- The decisecond allowance passed to Vampire for a finite search. -/
def proverDeciseconds (ms : Nat) : Nat := max 1 (ms / 100)

/-- At most one quarter of the remaining outer search time, with a strictly
larger allowance than the grounded run that already timed out. -/
def focusedGroundRetryCap (clock : SearchClock) (timedOutMs : Nat) : BaseIO (Option Nat) := do
  let cap := min 500 ((← clock.available).getD 2000 / 4)
  return if cap ≥ minSearchMs && proverDeciseconds cap > proverDeciseconds timedOutMs
    then some cap else none

def charge (clock : SearchClock) (ms : Nat) : BaseIO Unit :=
  match clock.remaining? with
  | none => pure ()
  | some ref => ref.modify (· - ms)

/-- Run `action`, charging its wall-clock duration. -/
def timed [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] (clock : SearchClock)
    (action : m α) : m α := do
  let start ← (IO.monoMsNow : BaseIO Nat)
  try action
  finally
    let stop ← (IO.monoMsNow : BaseIO Nat)
    clock.charge (stop - start)

/-- Run `action` on a clock of at most `cap` milliseconds of this one. Time
the action leaves unspent stays with this clock. On an unlimited clock the
slice is a fresh clock of `cap` milliseconds. -/
def slice [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] (clock : SearchClock) (cap : Nat)
    (action : SearchClock → m α) : m α := do
  match clock.remaining? with
  | none => action ⟨some (← (IO.mkRef cap : BaseIO (IO.Ref Nat)))⟩
  | some ref =>
    let allotted := min cap (← (ref.get : BaseIO Nat))
    let sub ← (IO.mkRef allotted : BaseIO (IO.Ref Nat))
    try action ⟨some sub⟩
    finally
      let left ← (sub.get : BaseIO Nat)
      (ref.modify (· - (allotted - min allotted left)) : BaseIO Unit)

/-- Independent copies for searches that run at the same time: each may use
the whole allowance. `settle` charges this clock with the largest spending. -/
def fork (clock : SearchClock) (count : Nat) : BaseIO (Array SearchClock) := do
  match clock.remaining? with
  | none => return Array.replicate count unlimited
  | some ref =>
    let allowance ← ref.get
    (Array.range count).mapM fun _ => return ⟨some (← IO.mkRef allowance)⟩

def settle (clock : SearchClock) (forks : Array SearchClock) : BaseIO Unit := do
  let some ref := clock.remaining? | return
  let allowance ← ref.get
  let mut spent := 0
  for fork in forks do
    if let some left ← fork.available then
      spent := max spent (allowance - min allowance left)
  ref.modify (· - spent)

end SearchClock

end VampireHammer.IR
