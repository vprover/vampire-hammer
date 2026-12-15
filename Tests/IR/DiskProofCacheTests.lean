import Lean

open Lean System

private def proofSource (goal : String) (premise : String) : String := s!"
import VampireHammer

set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.datatypes false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 3

theorem cachedAcrossProcesses (p q : Prop) (h g : p → q) (hp : p) : {goal} := by
  vampire only [{premise}, hp]
"

private def auxSource : String := "
import VampireHammer

open Lean Meta Elab Tactic

elab \"cacheAuxProof\" : tactic => withMainContext do
  VampireHammer.IR.Cache.withCache \"auxiliary proof regression\" do
    logInfo \"constructed auxiliary proof\"
    let target ← getMainTarget
    let equality := target.appArg!
    let refl ← mkEqRefl equality.appArg!
    let inner ← mkAuxTheorem equality refl (kind? := some `_simp) (cache := false)
    let outer ← mkAuxTheorem equality inner (kind? := some `_simp) (cache := false)
    let proof ← mkAppM ``And.intro #[outer, outer]
    closeMainGoal `cacheAuxProof proof

theorem cachedAuxiliary.{u} {α : Type u} (a : α) : a = a ∧ a = a := by
  cacheAuxProof
"

private def entries (directory : FilePath) : IO (Array FilePath) := do
  unless ← directory.isDir do
    throw <| IO.userError "the tactic did not create its disk cache directory"
  let files ← directory.readDir
  return files.filterMap fun file =>
    if file.fileName.startsWith "proof-" && file.fileName.endsWith ".json" then
      some file.path
    else none

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw <| IO.userError message

private def readEntry (path : FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok entry => return entry
  | .error message => throw <| IO.userError message

#eval IO.FS.withTempDir fun temporary => do
  let source := temporary / "Probe.lean"
  let cacheDir := temporary / "cache"
  let count := temporary / "prover-count"
  let project ← IO.currentDir
  let executable := project / "Tests/testdata/scripts/counting-vampire.sh"
  let compile (label : String) (goal premise : String) (launches : Nat)
      (options : Array String := #[]) : IO Unit := do
    IO.FS.writeFile source (proofSource goal premise)
    IO.FS.writeFile count ""
    let output ← IO.Process.output {
      cmd := "lean"
      args := #[s!"-Dvampire.cacheDir={cacheDir}",
        s!"-Dvampire.executable={executable}"] ++ options ++ #[source.toString]
      env := #[("VAMPIRE_COUNT_FILE", some count.toString)]
    }
    check (output.exitCode == 0) s!"{label} failed to check in Lean:\n{output.stdout}\n{output.stderr}"
    check (!(output.stdout.contains "uses 'sorry'".toSlice))
      s!"{label} unexpectedly used sorry:\n{output.stdout}"
    let calls ← IO.FS.lines count
    check (calls.size == launches)
      s!"{label} launched Vampire {calls.size} times, expected {launches}:\n{output.stdout}"

  compile "cold query" "q" "h" 1
  let #[first] ← entries cacheDir | throw <| IO.userError "expected one disk cache entry"
  compile "same query in another Lean process" "q" "h" 0

  compile "disk cache disabled" "q" "h" 1 #["-Dvampire.diskCache=false"]
  compile "all caching disabled" "q" "h" 1 #["-Dvampire.cache=false"]
  IO.FS.writeFile first "{malformed"
  compile "malformed entry" "q" "h" 1
  compile "entry replaced after malformed input" "q" "h" 0

  compile "different named premise" "q" "g" 1
  compile "same changed premise" "q" "g" 0
  let some other := (← entries cacheDir).find? (· != first) |
    throw <| IO.userError "the changed premise did not get its own entry"
  IO.FS.writeBinFile first (← IO.FS.readBinFile other)
  compile "valid entry for the wrong key" "q" "h" 1
  compile "entry replaced after a key mismatch" "q" "h" 0
  let original ← readEntry first
  compile "different goal" "q ∧ p" "h" 1
  let some changedGoal := (← entries cacheDir).find? fun path => path != first && path != other |
    throw <| IO.userError "the changed goal did not get its own entry"
  compile "same changed goal" "q ∧ p" "h" 0

  -- A valid format and exact key still require a kernel check against this goal.
  let wrongProof := (← readEntry changedGoal).setObjVal! "key" (original.getObjValD "key")
  IO.FS.writeFile first wrongProof.compress
  compile "valid entry with proof of a different theorem" "q" "h" 1
  compile "entry replaced after a failed kernel check" "q" "h" 0

  IO.FS.writeFile source auxSource
  let runAux (expectedCold : Bool) : IO Unit := do
    let output ← IO.Process.output {
      cmd := "lean"
      args := #[s!"-Dvampire.cacheDir={cacheDir}", source.toString]
    }
    check (output.exitCode == 0)
      s!"auxiliary proof failed to check in Lean:\n{output.stdout}\n{output.stderr}"
    check (output.stdout.contains "constructed auxiliary proof".toSlice == expectedCold)
      s!"expected auxiliary proof to be constructed: {expectedCold}\n{output.stdout}"
    check (!(output.stdout.contains "uses 'sorry'".toSlice))
      s!"auxiliary proof unexpectedly used sorry:\n{output.stdout}"
  runAux true
  runAux false
