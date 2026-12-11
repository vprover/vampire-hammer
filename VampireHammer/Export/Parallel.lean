import VampireHammer.Options

register_option vampire.raceWorker : Bool := {
  defValue := false
  descr := "Internal (set by vampire): the code runs in a worker of a parallel race"
}

namespace VampireHammer.Export.Internal

open Lean Meta

/-- On a single allocated processor, retain both alternatives without running
two provers at once. A failed attempt restores the complete Lean state. -/
def firstSuccessfulMeta (actions : Array (MetaM α)) : MetaM α := do
  let saved ← saveState
  let mut errors := #[]
  for action in actions do
    try return ← action
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      errors := errors.push error.toMessageData
      saved.restore
  throwError m!"All sequential Vampire attempts failed:\n{MessageData.joinSep errors.toList m!"\n"}"

/-- Race isolated metavariable states. Only a successful worker's complete state
is committed. Fresh names are split by `wrapAsync`; cancellation reaches external
processes through the worker's token.

**Lean's task pool.** The workers are dedicated threads, but the elaboration
running the race is a thread of Lean's task pool, which has a single thread
with `-j 1`. Workers must not end up waiting for pool work that only that
blocked thread could do:

* With `Elab.async` (Lean's default) `addDecl` queues its kernel check as a
  pool task on `env.checked`, and later declarations wait for it; the
  workers' replays add declarations (`grind`'s and `simp`'s auxiliary
  theorems). The workers run with `Elab.async` off, so their declarations are
  checked on their own thread, and the elaboration finishes the pending
  checks before it starts them. A nested race, inside a worker
  (`vampire.raceWorker`), does not: there `env.checked` includes the work of
  the enclosing worker itself.
* The elaboration waits for the workers with `IO.wait`, which lets the pool
  replace a blocked thread; sleep-polling or `IO.waitAny` does not.

The losing workers are cancelled and joined for at most `joinMs`
milliseconds; one still waiting ends once elaboration moves on, and its state
is its own copy. -/
def raceMeta (actions : Array (MetaM α)) (joinMs : Nat := 2000) : MetaM α := do
  if actions.isEmpty then throwError "No parallel Vampire attempts were available"
  let context ← read
  let state ← get
  let parent := (← readThe Core.Context).cancelTk?
  -- Keep the registry in a ref: a return/exception in the try body must not
  -- roll local mutations back before the finally block cancels the workers.
  let workers ← IO.mkRef #[]
  unless vampire.raceWorker.get (← getOptions) do
    discard <| IO.wait (← getEnv).checked
  let synchronous (core : Core.Context) : Core.Context :=
    { core with options := (Elab.async.set core.options false).setBool `vampire.raceWorker true }
  try
    for action in actions do
      let token ← IO.CancelToken.new
      if let some parent := parent then parent.onSet token.set
      let wrapped ← withTheReader Core.Context synchronous <| Core.wrapAsync (fun () => do
        let (value, metaState) ← action.run context state
        return (value, ← get, metaState)) (some token)
      let task ← (wrapped ()).asTask .dedicated
      workers.modify (·.push (token, task))
    let mut pending := (← workers.get).map (·.2)
    let mut errors : Array MessageData := #[]
    while !pending.isEmpty do
      Core.checkInterrupted
      -- Block with `IO.wait` until a worker finishes (see above).
      let finished ← IO.Promise.new
      for task in pending do
        discard <| BaseIO.mapTask (sync := true) (fun _ => finished.resolve ()) task
      discard <| IO.wait finished.result?
      let mut next := #[]
      for task in pending do
        if ← IO.hasFinished task then
          match task.get with
          | .ok (value, coreState, metaState) =>
            set coreState
            set metaState
            return value
          | .error error =>
            -- A runtime error (`maxRecDepth` in one worker's `simp`, its
            -- heartbeats) ends that worker only: the others may still succeed.
            if error.isInterrupt then throw error
            errors := errors.push error.toMessageData
        else next := next.push task
      pending := next
    throwError m!"All parallel Vampire attempts failed:\n{MessageData.joinSep errors.toList m!"\n"}"
  finally
    for (token, _) in ← workers.get do token.set
    let start ← IO.monoMsNow
    let mut pending := (← workers.get).map (·.2)
    while !pending.isEmpty && (← IO.monoMsNow) - start < joinMs do
      pending ← pending.filterM fun task => return !(← IO.hasFinished task)
      unless pending.isEmpty do IO.sleep 10

end VampireHammer.Export.Internal
