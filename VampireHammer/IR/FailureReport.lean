import VampireHammer.IR.SearchClock
import VampireHammer.IR.Certificates
import Std.Sync.Mutex

/-! Diagnostics for one tactic call, independent of Lean's rollback and search scheduling. -/

namespace VampireHammer.IR.FailureReport

open Lean

inductive Stage where
  | preparation | premiseSelection | premiseNormalization | grounding
  | definitionAlignment | inverseDiscovery | translation | rendering | export
  | search | process | solverOutput | unavailableCertificate
  | status (verdict : String) (limitMs : Option Nat)
  | budget (remainingMs : Nat)
  | decode (verdict : String) | validation (verdict : String) | replay (verdict : String)
  | groundExport (verdict : String) | proofCheck
  deriving BEq

def Stage.label : Stage → String
  | .preparation => "goal preparation"
  | .premiseSelection => "premise selection"
  | .premiseNormalization => "premise normalization"
  | .grounding => "instance grounding"
  | .definitionAlignment => "definition alignment"
  | .inverseDiscovery => "inverse discovery"
  | .translation => "IR translation"
  | .rendering => "TPTP rendering"
  | .export => "export"
  | .search | .status .. | .budget _ | .solverOutput => "search"
  | .unavailableCertificate => "certificate lookup"
  | .process => "Vampire process"
  | .decode _ => "proof decoding"
  | .validation _ => "proof validation"
  | .replay _ => "Lean replay"
  | .groundExport _ => "ground export"
  | .proofCheck => "Lean proof checking"

structure Entry where
  route : String
  stage : Stage
  detail : String
  original : String := ""
  heartbeat : Bool := false
  deriving BEq

def isModelVerdict (verdict : String) : Bool :=
  verdict == "Satisfiable" || verdict == "CounterSatisfiable"

private inductive SearchResults where
  | none | allModels | other
  deriving BEq

structure Recorder where
  private entries : Std.Mutex (Array Entry)
  /-- Shared even across successful scopes. A refutation on a completed
  decomposition branch still rules out an all-model result for the call. -/
  private searchResults : Std.Mutex SearchResults
  certificates : Certificates.Session := .normal

def noteSearchVerdict (report? : Option Recorder) (verdict : String) : BaseIO Unit := do
  let some report := report? | return
  report.searchResults.atomically <| modify fun results =>
    if isModelVerdict verdict then
      if results == .none then .allModels else results
    else .other

/-- Recover only after an unsuccessful search or reconstruction. In
particular, a bad premise or failed prover launch must remain visible. -/
def canLeaveOpen (report : Recorder) : BaseIO Bool := do
  let entries ← report.entries.atomically get
  let mut attempted := false
  for entry in entries do
    if entry.heartbeat then return false
    match entry.stage with
    | .process | .solverOutput | .preparation | .premiseSelection | .proofCheck
    | .decode _ | .validation _ => return false
    | .budget _ | .replay _ | .unavailableCertificate => attempted := true
    | .status verdict _ =>
      if isModelVerdict verdict || ["Timeout", "GaveUp", "ResourceOut", "Unknown"].contains verdict then
        attempted := true
    | _ => pure ()
  return attempted

private def compact (s : String) : String :=
  let s := s.trimAscii.toString
  if s.length > 750 then s.take 750 |>.toString |>.append " …" else s

private def add (report : Recorder) (entry : Entry) : BaseIO Unit := do
  if entry.stage == .process then
    report.searchResults.atomically (set SearchResults.other)
  report.entries.atomically do
    let entries ← get
    if !entries.contains entry then
      set (entries.push entry)

def record [Monad m] [MonadLiftT BaseIO m] (report? : Option Recorder)
    (route : String) (stage : Stage) (detail : String := "") (original : String := "") : m Unit := do
  let some report := report? | return
  (add report { route, stage, detail := compact detail, original := compact original } : BaseIO Unit)

private initialize timingCounter : Std.Mutex Nat ← Std.Mutex.new 0

/-- Write a stage marker before running the action, so an external kill leaves the
active stages visible. An ordinary return or exception closes the marker. -/
def timed [Monad m] [MonadLiftT IO m] [MonadLiftT BaseIO m] [MonadFinally m]
    (route : String) (stage : Stage) (action : m α) : m α := do
  let some path ← (IO.getEnv "VAMPIRE_TIMING_LOG" : IO _) | return ← action
  let start ← (IO.monoNanosNow : BaseIO Nat)
  let id ← timingCounter.atomically (m := BaseIO) do
    let n ← get
    set (n + 1)
    return s!"{start}-{n}"
  let write (event : String) : IO Unit := do
    discard <| (do
      let file ← IO.FS.Handle.mk path .append
      file.putStrLn s!"STAGE\t{event}\t{stage.label}\t{route}\t{id}").toBaseIO
  write "ENTER"
  try action finally write "LEAVE"

def stage [Monad m] [MonadLiftT IO m] [MonadLiftT BaseIO m] [MonadFinally m]
    [MonadExcept Exception m] [MonadRuntimeException m] [AddMessageContext m]
    (report? : Option Recorder) (route : String) (stage : Stage) (action : m α) : m α :=
  timed route stage <| tryCatchRuntimeEx action fun error => do
    if let some report := report? then
      let message ← addMessageContext error.toMessageData
      let detail := compact (← (message.toString : BaseIO String))
      (add report { route, stage, detail, original := detail, heartbeat := error.isMaxHeartbeat } :
        BaseIO Unit)
    throw error

/-- Keep failures of a speculative action only when the action itself fails. -/
def withScope [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    [MonadExcept Exception m] [MonadRuntimeException m]
    (parent : Recorder) (action : Recorder → m α) : m α := do
  let child := { parent with entries := ← Std.Mutex.new #[] }
  tryCatchRuntimeEx (action child) fun error => do
    let entries ← child.entries.atomically (m := BaseIO) get
    for entry in entries do
      (add parent entry : BaseIO Unit)
    throw error

private def Stage.summary (stage : Stage) : String :=
  match stage with
  | .unavailableCertificate => "no saved certificate matches this export"
  | .process => "Vampire process failed. Check vampire.executable and the prover options."
  | .solverOutput => "Vampire's portfolio worker lost its output before returning a verdict"
  | .status verdict limit? =>
    let szs := s!"(SZS status {verdict})"
    match verdict with
    | "Timeout" =>
      let limit := (limit?.map fun ms => s!" with a search allowance of {ms} ms").getD ""
      s!"Vampire timed out {szs}{limit}. Increase vampire.timeLimit or narrow the selected premises."
    | "Satisfiable" | "CounterSatisfiable" =>
      s!"Vampire found a model of the exported problem {szs}."
    | "ResourceOut" =>
      s!"Vampire hit a resource limit {szs}. Inspect Vampire's output or narrow the selected premises."
    | "MemoryOut" =>
      s!"Vampire hit a memory limit {szs}. Check its memory settings or narrow the selected premises."
    | "GaveUp" =>
      s!"Vampire ended the search without a refutation {szs}. The search was inconclusive. Inspect vampire_export and the prover options."
    | "Unknown" =>
      s!"Vampire ended the search without a refutation {szs}. Inspect Vampire's output and the prover options."
    | _ =>
      s!"Vampire ended the search without a refutation {szs}. Inspect vampire_export and the prover options."
  | .budget ms =>
    s!"search budget exhausted before another Vampire run ({ms} ms left for this route, minimum {SearchClock.minSearchMs} ms). Adjust vampire.timeLimit or the route's share."
  | .decode s | .validation s =>
    s!"Vampire reported a refutation (SZS status {s}), but {stage.label} failed. Set vampire.outputPath to save the exported problem and Vampire output."
  | .replay s | .groundExport s =>
    s!"Vampire reported a refutation (SZS status {s}), but {stage.label} failed. Enable trace.vampire.routes for reconstruction details."
  | _ => s!"failed during {stage.label}"

private def Stage.isPreprocessing : Stage → Bool
  | .preparation | .premiseSelection | .premiseNormalization | .grounding
  | .definitionAlignment | .inverseDiscovery | .translation | .rendering | .export => true
  | _ => false

private def Entry.summary (entry : Entry) : String :=
  if entry.heartbeat && entry.stage.isPreprocessing then
    s!"Preprocessing exhausted Lean's heartbeat limit during {entry.stage.label}. Increase maxHeartbeats or narrow the selected premises."
  else entry.stage.summary

private def Entry.priority (entry : Entry) : Nat :=
  if entry.heartbeat && entry.stage.isPreprocessing then 0
  else match entry.stage with
  | .decode _ | .validation _ | .replay _ | .groundExport _ => 1
  | .status .. | .process | .solverOutput => 2
  | .budget _ => 4
  | .export => 5
  | _ => 3

def withReport (action : Recorder → Elab.Tactic.TacticM α)
    (heading : String := "vampire: failed to close the goal")
    (certificates : Certificates.Session := .normal) : Elab.Tactic.TacticM α := do
  let report : Recorder := ⟨← Std.Mutex.new #[], ← Std.Mutex.new .none, certificates⟩
  tryCatchRuntimeEx (action report) fun error => do
    let .error ref _ := error | throw error
    let entries ← report.entries.atomically (m := BaseIO) get
    let allModels := (← report.searchResults.atomically (m := BaseIO) get) == .allModels
    if entries.isEmpty && !allModels then throw error
    let originalMessage ← addMessageContext error.toMessageData
    let original := compact (← originalMessage.toString)
    let mut distinct := #[]
    for entry in entries do
      -- Inner stages record first as an exception unwinds on a route.
      unless distinct.any (fun e : Entry =>
        (e.summary == entry.summary && e.detail == entry.detail) ||
          (e.route == entry.route && !entry.original.isEmpty && e.original == entry.original)) do
        distinct := distinct.push entry
    distinct := distinct.qsort fun a b =>
      if a.priority == b.priority then
        if a.route == b.route then a.detail < b.detail else a.route < b.route
      else a.priority < b.priority
    let mut lines := #[]
    for e in distinct.extract 0 6 do
      let detail := if e.detail.isEmpty then "" else s!"\n    {e.detail}"
      let summary := match e.stage with
        | .status verdict _ =>
          if !allModels && isModelVerdict verdict then
            e.summary ++ " Check whether a needed Lean premise or definition is missing from vampire_export."
          else e.summary
        | _ => e.summary
      lines := lines.push s!"  {e.route}: {summary}{detail}"
    if distinct.size > 6 then
      lines := lines.push s!"  {distinct.size - 6} further failures. Enable trace.vampire.routes for route details."
    let explained := entries.any (·.original == original)
    unless explained do
      lines := lines.push s!"  Original error: {original}"
    if allModels then
      lines := lines.push "  Every Vampire search returned a model. The Lean statement may fail under its hypotheses, or the export may be too weak. Check for a counterexample and inspect the premises and definitions with vampire_export."
    let msg := m!"{heading}\n{String.intercalate "\n" lines.toList}"
    let msg := if error.isRuntime then MessageData.tagged error.toMessageData.stripNestedTags.kind msg else msg
    throw (.error ref msg)

end VampireHammer.IR.FailureReport
