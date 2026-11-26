import VampireHammer

/-! A prover that never returns is stopped at the wall-clock deadline (time
limit plus grace), together with its child processes. -/

set_option vampire.executable "Tests/testdata/scripts/mock-hang.sh"
set_option vampire.timeLimit 1

/-- info: vampire: tf0, SZS status Timeout -/
#guard_msgs (info, drop warning) in
example (p : Prop) (h : p) : p := by
  vampire_status [h]
  sorry

-- The tactic reports the deadline as Vampire's timeout.
set_option vampire.directProof false in
example (p : Prop) (h : p) : p := by
  fail_if_success vampire [h]
  exact h

-- No process of the mock is left running.
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "pgrep", args := #["-f", "sleep 600"] }
  -- `pgrep` exits with 0 exactly when some process matches.
  if out.exitCode == 0 then
    throw <| IO.userError s!"processes of the hung prover survived: {out.stdout}"
