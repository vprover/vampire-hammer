import Lean

/-!
# Running the prover

One process runner for both routes. It feeds the problem on stdin, stops the
process when Lean cancels the elaboration, and enforces an optional
wall-clock deadline.

The deadline guards against a prover that never returns. Vampire's portfolio
mode has been observed to hang: a worker blocked on a futex while the main
process waited for it, long after the time limit. On cancellation or deadline,
the prover's process group (including portfolio workers) is killed. A missed
deadline is reported in the output as
`% SZS status Timeout`, which callers already treat as a timeout.
-/

namespace VampireHammer

open Lean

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
kill the process group. A missed deadline places an SZS timeout before the
captured stdout. -/
def runProcess (args : IO.Process.SpawnArgs) (input : String) (deadlineMs? : Option Nat := none) :
    CoreM IO.Process.Output := do
  -- On Unix an exec failure can be reported only by the child (exit 255),
  -- rather than by spawn. Diagnose a missing configured path before forking.
  if args.cmd.contains "/" then
    let executable : System.FilePath := args.cmd
    unless ← executable.pathExists do
      throwError "Could not start Vampire executable `{args.cmd}`: file does not exist"
  let start ← IO.monoMsNow
  let spawned ← (IO.Process.spawn {
    args with stdout := .piped, stderr := .piped, stdin := .piped, setsid := true
  }).toBaseIO
  let child ← match spawned with
    | .ok child => pure child
    | .error error => throwError "Could not start Vampire executable `{args.cmd}`: {error}"
  let (stdin, child) ← child.takeStdin
  let stop (exitCode? : Option UInt32) : IO UInt32 := do
    if System.Platform.isWindows then
      child.kill
    else
      -- Signal the group even after its leader exits. Its workers may still
      -- hold the other ends of our pipes or ignore SIGTERM.
      let result ← (IO.Process.output {
        cmd := "kill", args := #["-KILL", "--", s!"-{child.pid}"]
      }).toBaseIO
      unless (result.toOption.map (·.exitCode)) == some 0 do
        discard <| child.kill.toBaseIO
    match exitCode? with
    | some exitCode => pure exitCode
    | none => child.wait
  -- Write from a separate task so that a cancellation is noticed during a
  -- large write too. The handle is closed (EOF) once the task finishes. A
  -- process that exits without reading its input only causes a write error
  -- here, which is ignored: its exit code and output decide the outcome.
  let writeInput ← IO.asTask (do stdin.putStr input; stdin.flush) .dedicated
  let stdout ← IO.asTask child.stdout.readToEnd .dedicated
  let stderr ← IO.asTask child.stderr.readToEnd .dedicated
  let waitForResult : CoreM (UInt32 × Bool) := do
    let mut exitCode? := none
    repeat
      if ← elaborationCancelled then
        discard <| stop exitCode?
        throwInterruptException
      -- Waiting for the leader alone is insufficient: workers may keep
      -- stdin or an output pipe open after the leader exits.
      if exitCode?.isNone then exitCode? ← child.tryWait
      if let some exitCode := exitCode? then
        if (← IO.hasFinished stdout) && (← IO.hasFinished stderr) &&
            (← IO.hasFinished writeInput) then
          return (exitCode, false)
      if let some deadline := deadlineMs? then
        if (← IO.monoMsNow) - start ≥ deadline then
          return (← stop exitCode?, true)
      IO.sleep 10
    unreachable!
  let (exitCode, timedOut) ← waitForResult
  let stdout ← IO.ofExcept stdout.get
  let stdout := if timedOut then
      s!"% SZS status Timeout\n% Killed after the wall-clock deadline of {deadlineMs?.getD 0} ms\n" ++ stdout
    else stdout
  pure { exitCode, stdout, stderr := ← IO.ofExcept stderr.get }

end VampireHammer
