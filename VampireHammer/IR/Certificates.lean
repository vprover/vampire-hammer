import Lean

/-! Source-relative TSTP certificates. The query fingerprint routes proofs to
exports, never establishes validity. Every proof goes through ordinary IR
decoding, validation, reconstruction and Lean checking. -/

namespace VampireHammer.IR.Certificates

open Lean

structure Entry where
  query : Option UInt64
  stdout : String
  deriving BEq, Inhabited

/-- Each tactic invocation has its own collection, including its recursive
subgoals. Recording and verification run sequentially. -/
inductive Session where
  | normal
  | record (found : IO.Ref (Array Entry))
  | replay (entries : Array Entry) (used : IO.Ref (Array Entry))

private def header := "% VampireHammer query v1 "

/-- Drop random strategy strings, temporary paths, timing and statistics. -/
private def proofText (stdout : String) : String := Id.run do
  let lines := stdout.splitOn "\n"
  let some status := lines.find? (·.contains "SZS status ") | return stdout
  let proof := lines.dropWhile (!·.contains "SZS output start Proof")
  if proof.isEmpty then return stdout
  let body := proof.takeWhile (!·.contains "SZS output end Proof")
  return String.intercalate "\n" (status :: body ++ ["% SZS output end Proof", ""])

def Session.remember (session : Session) (input stdout : String) : BaseIO Unit := do
  let .record found := session | return
  let entry : Entry := ⟨some (hash input), proofText stdout⟩
  -- Prefer the latest response when a retry obtains a different proof.
  found.modify fun es => (es.filter (·.query != entry.query)).push entry

/-- A missing query is an unavailable route, never permission to start Vampire. -/
def find? (entries : Array Entry) (input : String) : Option Entry :=
  let key := hash input
  entries.find? (·.query.all (· == key))

def Session.accept (session : Session) (input : String) : BaseIO Unit := do
  let .replay entries used := session | return
  let some entry := find? entries input | return
  used.modify fun es => if es.contains entry then es else es.push entry

private def sourceDir : CoreM System.FilePath := do
  return (System.FilePath.mk (← getFileName)).parent.getD "."

def load (file : String) : CoreM Entry := do
  let path := (← sourceDir) / file
  unless ← path.pathExists do throwError "vampire_replay: missing certificate {path}"
  let text ← IO.FS.readFile path
  let first :: body := text.splitOn "\n" | throwError "vampire_replay: empty certificate {path}"
  -- A standalone TSTP proof can also be supplied without our routing
  -- comment. Try it against the exports and require ordinary checked replay.
  unless first.startsWith "% VampireHammer query" do
    if text.trimAscii.isEmpty then throwError "vampire_replay: empty certificate {path}"
    return ⟨none, text⟩
  let some key := (first.dropPrefix header).toString.toNat?
    | throwError "vampire_replay: invalid certificate header in {path}"
  unless first.startsWith header && key < 2^64 do
    throwError "vampire_replay: invalid query fingerprint in {path}"
  return ⟨some key.toUInt64, String.intercalate "\n" body⟩

/-- Content-derived names keep independent branches and edits separate.
Never overwrite an existing file with different contents. -/
def save (entry : Entry) : CoreM String := do
  let some key := entry.query | throwError "vampire?: missing export fingerprint"
  let text := s!"{header}{key}\n{entry.stdout}"
  let file := s!"vampire-proofs/{hash text}.tstp"
  let dir ← sourceDir
  let path := dir / file
  IO.FS.createDirAll (dir / "vampire-proofs")
  if ← path.pathExists then
    unless (← IO.FS.readFile path) == text do
      throwError "vampire?: refusing to overwrite different certificate {path}"
  else
    let handle ← IO.FS.Handle.mk path .writeNew
    handle.putStr text
    handle.flush
  return file

end VampireHammer.IR.Certificates
