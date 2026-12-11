import VampireHammer

-- Keep the route-specific protocol deterministic under the parallel default.
set_option vampire.parallel false
set_option vampire.use_portfolio false

set_option vampire.directProof false
set_option vampire.decomposeGoals false
set_option vampire.attributeLemmas false
set_option vampire.lawInstances false
set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.cache false

open Lean Elab Tactic VampireHammer.IR

private def declarations (problem : String) : Array (String × String) :=
  (problem.splitOn "\n").toArray.filterMap fun line => do
    guard (line.startsWith "tff(")
    let [_, declaration] := line.splitOn ", type, " | none
    let [name, type] := declaration.splitOn ": " | none
    guard (type.endsWith ").")
    return (name, (type.dropEnd 2).toString)

private def scalarSort (declarations : Array (String × String)) (name : String) : Option String :=
  (declarations.find? fun (symbol, type) => symbol.endsWith s!"_{name}" && type == "$tType").map (·.1)

private def usesScalarOperation (problem : String) (isOperation :
    Array (String × String) → String → String → Bool) : Bool := Id.run do
  let declarations := declarations problem
  let some goal := (problem.splitOn "\n").find? (·.contains ", negated_conjecture,") | return false
  return declarations.any fun (symbol, type) =>
    goal.contains s!"{symbol}(" && isOperation declarations symbol type

private def stringLength (problem : String) : Bool :=
  usesScalarOperation problem fun declarations name type => Id.run do
    let some strings := scalarSort declarations "String" | return false
    let some naturals := scalarSort declarations "Nat" | return false
    return name.endsWith "_length" && type == s!"({strings} > {naturals})"

private def bitvectorAdd (problem : String) : Bool :=
  usesScalarOperation problem fun declarations name type => Id.run do
    let some bits := scalarSort declarations "BitVec" | return false
    if name.endsWith "_add" then return type == s!"(({bits} * {bits}) > {bits})"
    return name.contains "_hAdd_" && declarations.any fun (instanceSort, sortType) =>
      instanceSort.contains "_HAdd_" && sortType == "$tType" &&
        type == s!"(({instanceSort} * {bits} * {bits}) > {bits})"

private def replayScalar (checkSignature : String → Bool) : TacticM Unit := do
  let directory := ("artifacts" : System.FilePath) /
    s!"scalar-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDirAll "artifacts"
  IO.FS.createDir directory
  try
    withOptions (·.set `vampire.outputPath (directory / "problem.p").toString) do
      let premise ← `(irFact| $(mkIdent `h):ident)
      withoutRecover <| evalTactic (← `(tactic| vampire [$premise]))
    let inputs := (← directory.readDir).filter fun entry =>
      entry.fileName.startsWith "problem.tf0-" && entry.fileName.endsWith ".p"
    unless ← inputs.anyM (fun entry => checkSignature <$> IO.FS.readFile entry.path) do
      throwError "expected the scalar operation with its original domains in a fresh typed Vampire input"
  finally
    IO.FS.removeDirAll directory

-- Replay checks the Lean meaning of the scalar operations, and the same
-- prover runs produce the typed inputs inspected by this regression.
theorem string_scalar_replay (P : Nat → Prop) (s : String) (h : P s.length) : P s.length := by
  run_tac replayScalar stringLength

theorem bitvector_scalar_replay (P : BitVec 4 → Prop) (x : BitVec 4) (h : P (x + 1)) : P (x + 1) := by
  run_tac replayScalar bitvectorAdd

#print axioms string_scalar_replay
#print axioms bitvector_scalar_replay
