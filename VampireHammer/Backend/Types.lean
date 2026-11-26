import VampireHammer.Backend.Certificate

/-!
The data contract between TPTP decoding, sequential replay, and rule handlers.

These structures carry formulas, parent proofs, and certificates; they do not
parse annotations or construct proofs. Public names remain in `Backend` so
existing replay code can keep importing `VampireHammer.Backend`.
-/

namespace VampireHammer.Backend

open Lean Meta Elab Tactic

/-- A named outer universal binder of a decoded TFF formula. -/
structure FormulaBinder where
  /-- TPTP spelling used by a substitution, such as `X0`. -/
  name : String
deriving Repr, BEq

/-- A propositional node retained as an optional SAT-replay hint. -/
structure SatProofStep where
  name : String
  parents : Array ParentRef
  rule : String
deriving Repr

structure SatProof where
  root : String
  steps : Array SatProofStep
deriving Repr

/-- A decoded proof-DAG node; inference metadata remains in the
parser-derived form above. -/
structure Step where
  /-- Unique TSTP node name, used as the replay-DAG key. -/
  name : String
  /-- Names of its leading universal binders. -/
  binders : Array FormulaBinder
  /-- Original existential names in outer-to-inner, left-to-right syntax
  traversal order, retained before decoding erases binder names. Skolem
  replay uses them to label the original variables and match their occurrences
  to the actual witnesses exposed by `exists_prenex`. -/
  existentialVariables : Array String := #[]
  /-- For an `avatar_definition` node, the named universal prefix of the
  component side of `spl ↔ component`.  It is separate from `binders`: the
  definition itself is closed, while expanding the component later introduces
  these variables.  `avatar_split_clause` certificates name them explicitly. -/
  componentBinders : Array FormulaBinder := #[]
  /-- Names of already reconstructed proof-DAG parents. -/
  parents : Array ParentRef
  /-- Exported `factN` name for an input node. -/
  sourceFact? : Option String
  /-- Rule metadata for a derived node. -/
  inference? : Option Inference
  /-- Whether the step lies in the clause phase, the sequential suffix that
  begins with the first `cnf_transformation`. -/
  clausePhase : Bool := false
  /-- The original SAT sub-DAG, checked independently if small enough. -/
  satProof? : Option SatProof := none
deriving Repr

/-- A previously reconstructed parent, available to an inference handler. -/
structure ParentProof where
  /-- The child node's reference to this parent. -/
  parent : ParentRef
  /-- Parent leading binders, needed to apply its unifier. -/
  binders : Array FormulaBinder
  /-- Original existential names in syntax traversal order. A following
  `skolemize` step matches them to its actual prenex witnesses; this list does
  not predict the transformed binder order. -/
  existentialVariables : Array String
  /-- Named universal prefix on the component side of an AVATAR definition.
  This preserves the `arg(definition, variable)` namespace used by Vampire's
  AVATAR-split certificate after ordinary formula decoding has erased names. -/
  componentBinders : Array FormulaBinder
  /-- The parent's original parser formula. This is retained so the `grind`
  fallback can temporarily recover ordinary `Or` syntax from its stored clause
  proof. -/
  target : Expr
  /-- Whether `proof` is stored in `Clause.Holds` form. Clause form begins at
  a `cnf_transformation` result and is retained by later descendants. -/
  clauseForm : Bool
  /-- The parent's decoded clause literals as Lean expressions. They still have de Bruijn variables for the parent's
  leading universals; clause conversion opens those binders before using them. -/
  clauseLiterals? : Option (Array Expr)
  /-- Proofs of the conjuncts in the parent's VampLean CNF result, computed on
  demand: only a `cnf_transformation` that cannot be proved directly needs
  them. `cnfify` and conjunction splitting run once per proof-DAG parent;
  sibling `cnf_transformation` nodes share the cached array. -/
  cnfCandidates : MetaM (Option (Array (Expr × Expr)))
  /-- Kernel-checked Lean proof assembled for the parent node. -/
  proof : Expr

/-- A SAT-trail node translated to local propositions. -/
structure SatClause where
  name : String
  literals : Array Expr
  parents : Array ParentRef
  rule : String

/-- Everything a reconstruction rule needs for one Vampire proof-DAG node.

`target`, `parents`, and `symbols` all belong to the same local first-order
signature. They contain readable TPTP names and are independent of lean-auto's
temporary `Lam2DAAF` context. `step` retains the parser metadata needed to
check the rule certificate. -/
structure RuleInput where
  /-- Parser-level information for the node being reconstructed. -/
  step : Step
  /-- The conclusion as a Lean proposition in the local TPTP signature. -/
  target : Expr
  /-- For a sequential post-CNF step, the conclusion literals decoded directly
  from TPTP. The expressions use the same outer de Bruijn variables as
  `target`; handlers instantiate them after opening those binders. -/
  clauseLiterals? : Option (Array Expr)
  /-- Reconstructed parent proofs in the exact DAG parent order. -/
  parents : Array ParentProof
  /-- Local `factN` hypothesis for a TPTP input node, if this is one. -/
  sourceProof? : Option Expr
  /-- All source proof fvars, removed before a fallback `grind` invocation. -/
  sourceFVars : Array FVarId
  /-- TPTP function and predicate names interpreted as local Lean variables.
  Resolution terms are decoded against this table only when their rule runs. -/
  symbols : Std.HashMap String Expr
  /-- Optional original SAT trail and root, used only as checked replay hints. -/
  satProof? : Option (String × Array SatClause) := none
  /-- Replay's `vampireInhabitantᵢ` witnesses, one per local sort. Calculus
  rules instantiate variables erased by an inference with them. Empty outside
  Replay, where handlers fall back to scanning the local context. -/
  inhabitants : Array Expr := #[]
  /-- Replay's AVATAR split atoms, taken from the decoded symbol kinds. `none`
  outside Replay, where `avatarAtoms` falls back to Vampire's `spl` spelling. -/
  avatarAtoms? : Option (Array Expr) := none
  /-- Replay's local hypotheses of the problem's datatype laws (induction,
  distinctness, injectivity; `IR/Datatypes.lean`). They are visible to the
  `grind` fallback only for datatype inferences. -/
  datatypeLaws : Array Expr := #[]

/-- Decide where the replay enters clause form. `Replay.decodeSteps` marks the
sequential suffix beginning with the first `cnf_transformation`; this decoder
mark is authoritative, rather than inferring the phase again from DAG parents. -/
def storesClauseForm (input : RuleInput) : Bool :=
  input.step.clausePhase

end VampireHammer.Backend
