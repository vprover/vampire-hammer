import Lean

/-!
Running tactic scripts inside reconstruction handlers.
-/

namespace VampireHammer

open Lean Meta

/-- `Lean.Elab.runTactic` without elaboration error recovery.

With recovery, a term that fails to elaborate is logged and replaced by
`sorry`, so an `exact` alternative inside `first | …` that does not fit would
"succeed" and the handler would return a proof containing `sorryAx`. Without
it, elaboration errors are thrown and `first` moves on to the next
alternative. -/
def runTacticStrict (mvarId : MVarId) (tactic : Syntax) :
    MetaM (List MVarId × Elab.Term.State) :=
  Elab.runTactic mvarId tactic (ctx := { errToSorry := false })

end VampireHammer
