import VampireHammer.IR

set_option vampire.executable "Tests/testdata/scripts/portfolio-recovery-vampire.sh"
set_option vampire.cache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.datatypes false
set_option vampire.parallel false
set_option vampire.use_portfolio true
set_option vampire.portfolioCores 1
set_option vampire.timeLimit 3

#eval show IO Unit from do
  IO.FS.createDirAll "artifacts"
  IO.FS.writeFile "artifacts/vampire-portfolio-recovery.log" ""

-- The failed worker announcement itself cannot prove this. The retry
-- invokes the real prover and Lean checks its proof.
#guard_msgs in
set_option vampire.irOptions "--random_seed 17" in
example (p q : Prop) (h : p → q) (hp : p) : q := by
  vampire only [h, hp]

set_option vampire.irOptions "--random_seed 18" in
example (_p : Prop) : True := by
  fail_if_success have : _p := by vampire only []
  trivial

set_option vampire.irOptions "--random_seed 19" in
example (_p : Prop) : True := by
  fail_if_success have : _p := by vampire only []
  trivial

#eval show IO Unit from do
  let log ← IO.FS.readFile "artifacts/vampire-portfolio-recovery.log"
  unless log == "portfolio 17\nvampire 17\nportfolio 18\nportfolio 19\n" do
    throw <| IO.userError s!"unexpected portfolio recovery calls: {log}"
