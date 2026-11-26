import VampireHammer.IR.Basic
import VampireHammer.IR.Check
import VampireHammer.IR.Reify
import VampireHammer.IR.Instances
import VampireHammer.IR.Structures
import VampireHammer.IR.Fibers
import VampireHammer.IR.Encoding
import VampireHammer.IR.Cache
import VampireHammer.IR.Monomorphize
import VampireHammer.IR.Interpret
import VampireHammer.IR.TPTP
import VampireHammer.IR.Proof.Syntax
import VampireHammer.IR.Proof.Decode
import VampireHammer.IR.Proof.Validate
import VampireHammer.IR.Replay
import VampireHammer.IR.IteAxioms
import VampireHammer.IR.Frontend

/-!
# Polymorphic IR

The `vampire` tactic translates the goal and its premises into a rank-1
polymorphic simply typed IR, exports it to TPTP (TF0/TF1/TH0/TH1), runs
Vampire, decodes its proof back into the IR, and replays it in Lean with the
shared inference handlers (`Backend`). See `docs/IR_DESIGN.md`.
-/
