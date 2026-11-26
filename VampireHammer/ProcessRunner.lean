import Lean

/-!
# Running the prover

One process runner for both routes. It feeds the problem on stdin, stops the
process when Lean cancels the elaboration, and enforces an optional
wall-clock deadline.

The deadline guards against a prover that never returns. Vampire's portfolio
mode has been observed to hang: a worker blocked on a futex while the main
process waited for it, long after the time limit. On cancellation or deadline,
the process *and its direct children* (the portfolio workers) are killed, so
none is left running. A missed deadline is reported in the output as
`% SZS status Timeout`, which callers already treat as a timeout.
-/

namespace VampireHammer

open Lean

/-- Kill a process and its direct children. Children first, so that none is
re-parented and left running. -/
def killProcessTree (pid : UInt32) : IO Unit := do
  discard <| (IO.Process.output { cmd := "pkill", args := #["-KILL", "-P", toString pid] }).toBaseIO
  discard <| (IO.Process.output { cmd := "kill", args := #["-KILL", toString pid] }).toBaseIO

/-- Whether Lean has asked the current elaboration to stop, e.g. because the
file was edited in the editor. -/
def elaborationCancelled : CoreM Bool := do
  if ← IO.checkCanceled then return true
  match (← read).cancelTk? with
  | some token => token.isSet
  | none => pure false

/-- The wall-clock deadline for a prover run with `timeLimitMs` milliseconds
of its own time limit: the limit plus 5 seconds or 25%, whichever is larger.
No deadline for an unlimited run (`0`). -/
def proverDeadline (timeLimitMs : Nat) : Option Nat :=
  if timeLimitMs == 0 then none else some (timeLimitMs + max 5000 (timeLimitMs / 4))

/-- Run a process with `input` on stdin and collect its output. Lean's
cancellation, and the deadline `deadlineMs?` (milliseconds since the start),
kill the process tree; a missed deadline is appended to stdout as an SZS
timeout. -/
def runProcess (args : IO.Process.SpawnArgs) (input : String) (deadlineMs? : Option Nat := none) :
    CoreM IO.Process.Output := do
  -- On Unix an exec failure can be reported only by the child (exit 255),
  -- rather than by spawn. Diagnose a missing configured path before forking.
  if args.cmd.contains "/" then
    let executable : System.FilePath := args.cmd
    unless ← executable.pathExists do
      throwError "Could not start Vampire executable `{args.cmd}`: file does not exist"
  let spawned ← (IO.Process.spawn { args with stdout := .piped, stderr := .piped, stdin := .piped }).toBaseIO
  let child ← match spawned with
    | .ok child => pure child
    | .error error => throwError "Could not start Vampire executable `{args.cmd}`: {error}"
  let (stdin, child) ← child.takeStdin
  -- Write from a separate task so that a cancellation is noticed during a
  -- large write too. The handle is closed (EOF) once the task finishes. A
  -- process that exits without reading its input only causes a write error
  -- here, which is ignored: its exit code and output decide the outcome.
  let _ ← IO.asTask (do stdin.putStr input; stdin.flush) .dedicated
  let stdout ← IO.asTask child.stdout.readToEnd .dedicated
  let stderr ← IO.asTask child.stderr.readToEnd .dedicated
  let start ← IO.monoMsNow
  let mut exitCode? ← child.tryWait
  let mut timedOut := false
  while exitCode?.isNone do
    if ← elaborationCancelled then
      killProcessTree child.pid
      discard <| child.wait
      throwInterruptException
    if let some deadline := deadlineMs? then
      if (← IO.monoMsNow) - start > deadline then
        killProcessTree child.pid
        exitCode? := some (← child.wait)
        timedOut := true
        break
    IO.sleep 10
    exitCode? ← child.tryWait
  let some exitCode := exitCode? | unreachable!
  let stdout ← IO.ofExcept stdout.get
  let stdout := if timedOut then
      stdout ++ s!"\n% Killed after the wall-clock deadline of {deadlineMs?.getD 0} ms\n% SZS status Timeout\n"
    else stdout
  pure { exitCode, stdout, stderr := ← IO.ofExcept stderr.get }

end VampireHammer
