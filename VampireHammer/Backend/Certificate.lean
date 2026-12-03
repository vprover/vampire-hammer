import Lean
import VampireHammer.THF.Syntax

/-!
Certificate data attached to Vampire proof steps: the generic annotation view
(`MetadataTerm`), inference records and the per-rule certificates decoded from
them. Nothing here depends on how formulas are represented.
-/

namespace VampireHammer.Backend

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

open Lean Meta Elab Tactic

/-- CNF occurrence indices refer to the projected parent; swaps refer to the
conclusion. Binder names are local to their respective formulas. -/
structure CnfCertificate where
  binders : Array (String × String)
  permutation : Array Nat
  swapped : Array Nat
  /-- The selected leaf of each conjunction, in left-to-right traversal order. -/
  projection : Array Nat := #[]
  deriving Inhabited, Repr

/-- The useful part of TPTP's generic annotation language.

This is deliberately a *lossless enough* view of the parser annotation rather
than a proof-specific AST. A future rule can inspect an annotation that this
backend does not yet understand without changing the C parser or the rest of
the replay pipeline. -/
inductive MetadataTerm where
  /-- A lower-case or quoted TPTP name, such as `f17` or `t_a1`. -/
  | atom (name : String)
  /-- A TPTP variable, such as the `Y0` in `b(X0,Y0)`. -/
  | variable (name : String)
  /-- A generic annotation function and its arguments. -/
  | application (name : String) (arguments : Array MetadataTerm)
  /-- TPTP square brackets, used for unifier and literal-reference lists. -/
  | list (entries : Array MetadataTerm)
  /-- TPTP tuple syntax, retained for rules that use positional metadata. -/
  | tuple (entries : Array MetadataTerm)
  /-- The source spelling of a number; only literal indices currently consume it. -/
  | number (text : String)
  /-- A quoted TPTP distinct object. -/
  | distinctObject (text : String)
  /-- A `head : tail` general term. -/
  | annotated (head tail : MetadataTerm)
  /-- A formula embedded in metadata. The current rule handlers do not decode it. -/
  | formula
  /-- Embedded THF terms retain their binders/types, including a diagnostic
  for a syntax alternative outside the supported simply typed fragment. -/
  | higherOrder (value : Except String THF.Term)
deriving Repr, BEq, Nonempty

/-- The substitution recorded for one parent of a resolution inference.

The right-hand side remains `MetadataTerm` here. It can mention a variable of
the resolvent, which has no Lean local expression until that conclusion's
quantifiers are opened during reconstruction. -/
structure ParentSubstitution where
  /-- Name of the parent clause named by `subs(parent, ...)`. -/
  parent : String
  /-- Source-binder name paired with its raw Vampire substitution value. -/
  bindings : Array (String × MetadataTerm)
deriving Repr, BEq

/-- A literal occurrence reported by Vampire.  Indices are zero based, as in
the TPTP proof annotation. -/
structure LiteralRef where
  /-- Parent clause in which the selected literal occurs. -/
  parent : String
  /-- Zero-based literal position in Vampire's flattened clause order. -/
  index : Nat
deriving Repr, BEq

/-- Proposed HOL cases certificate: the selected Boolean subterm and the
truth value substituted into its selected literal. -/
structure BooleanCaseInfo where
  literal : LiteralRef
  term : MetadataTerm
  replaceWithTrue : Bool
  occurrence? : Option Nat := none
deriving Repr, BEq

/-- Resolve a witness's ordered dependency subset against the parent scope.
Names must be distinct and must each identify exactly one parent binder. -/
def witnessDependencyIndices? (scope dependencies : Array String) : Option (Array Nat) := do
  guard (scope.toList.eraseDups.length == scope.size)
  guard (dependencies.toList.eraseDups.length == dependencies.size)
  dependencies.mapM fun name => scope.findIdx? (· == name)

/-- A witness rule preserves the whole parent scope. An explicit mapping is a
bijection from parent names to child names; absent metadata preserves the old
identical-scope convention. Return child positions in parent application order. -/
def witnessBinderIndices? (parent child : Array String)
    (mapping? : Option (Array (String × String))) : Option (Array Nat) := do
  guard (parent.size == child.size)
  guard (parent.toList.eraseDups.length == parent.size)
  guard (child.toList.eraseDups.length == child.size)
  match mapping? with
  | none =>
    guard (parent == child)
    pure (Array.range parent.size)
  | some mapping =>
    guard (mapping.size == parent.size)
    guard ((mapping.map (·.1)).toList.eraseDups.length == mapping.size)
    guard ((mapping.map (·.2)).toList.eraseDups.length == mapping.size)
    parent.mapM fun source => do
      let some (_, target) := mapping.find? (·.1 == source) | none
      child.findIdx? (· == target)

/-- Proposed replay certificate for a fresh extensionality difference
witness. Dependencies enumerate its arguments in application order. -/
structure NegativeExtensionalityInfo where
  literal : LiteralRef
  symbol : String
  dependencies : Array String
  binderMapping? : Option (Array (String × String)) := none
deriving Repr, BEq

structure QuantifierWitnessInfo where
  literal : LiteralRef
  symbol : String
  /-- Parent variable names, when every dependency is a variable. -/
  dependencies : Array String
  binderMapping? : Option (Array (String × String)) := none
  /-- Dependencies printed as arbitrary `$thf` terms, for a witness Vampire
  reused from its Skolem index. Empty when `dependencies` applies. -/
  dependencyTerms : Array MetadataTerm := #[]
  /-- Whether this step introduces the symbol (`new_symbols`). A reuse
  refers to an already bound witness. -/
  introduce : Bool := true
deriving Repr, BEq

/-- `heuristic_instantiation`: the universal proxy in the selected literal is
replaced by its predicate applied to `term`; `substitutions` is the type
instantiation of the parent. -/
structure QuantifierInstanceInfo where
  substitutions : Array ParentSubstitution
  literal : LiteralRef
  term : MetadataTerm
deriving Repr, BEq

/-- Proposed monomorphic choice instance. The introduction flag binds a fresh
operator; later instances may reuse only an already interpreted operator. -/
structure ChoiceAxiomInfo where
  symbol : String
  predicate : MetadataTerm
  variableName : String
  introduce : Bool
deriving Repr, BEq

structure FunctionalExtensionalityInfo where
  symbol : String
  leftVariable : String
  rightVariable : String
  introduce : Bool
deriving Repr, BEq

/-- One occurrence in an annotated EUF-to-AVATAR SAT conversion. -/
structure AvatarMapping where
  source : LiteralRef
  symbol : String
  positive : Bool
  definition : String
deriving Repr, BEq

/-- Parsed metadata shared by Vampire's binary resolution inferences.

The complete original annotation remains in `Inference.info`. This smaller
view keeps only the unifier and the two selected literal occurrences. -/
structure ResolutionInfo where
  /-- Explicit parent substitutions. Forward subsumption may omit parents
  whose substitution is empty. -/
  substitutions : Array ParentSubstitution
  /-- One selected literal entry for each parent. -/
  resolvedLiterals : Array LiteralRef
deriving Repr, BEq

/-- Metadata for `constrained_resolution`: an ordinary binary-resolution
certificate plus the number of `constraints([disequality(...)])` entries.
Vampire places exactly these disequalities first in the conclusion. -/
structure ConstrainedResolutionInfo where
  resolution : ResolutionInfo
  constraintCount : Nat
deriving Repr, BEq

/-- Metadata for `forward_subsumption_resolution`.

Vampire's current certificate names only the literal removed from the first
(main) parent. The selected occurrence in the subsuming side clause is not
printed: the backend recovers it by checking complementarity and that every
remaining side literal occurs in the main remainder. -/
structure ForwardSubsumptionInfo where
  /-- Explicit substitutions; unchanged parents may be omitted. -/
  substitutions : Array ParentSubstitution
  /-- The literal deleted from the first parent. -/
  removedLiteral : LiteralRef
deriving Repr, BEq

/-- Metadata for Vampire's ordinary factoring rule.

Vampire records the parent substitution in the usual `unifier` field and
identifies the duplicate occurrence removed from that parent with
`removed_literal(literal(parent,index))`. After applying the substitution, the
handler checks that this occurrence is definitionally equal to another literal
in the same clause. -/
structure FactoringInfo where
  substitutions : Array ParentSubstitution
  removedLiteral : LiteralRef
deriving Repr, BEq

/-- The parent mgu recorded for equality resolution. The affected negative
equality is recovered by comparing the instantiated parent with the child. -/
structure EqualityResolutionInfo where
  substitutions : Array ParentSubstitution
deriving Repr, BEq

/-- The parent mgu recorded for equality factoring. The selected and retained
positive equalities are recovered from the grounded clause and checked against
the complete child literal sequence. -/
structure EqualityFactoringInfo where
  substitutions : Array ParentSubstitution
deriving Repr, BEq

/-- Metadata for the basic two-parent superposition fragment.

`rewrittenLiteral` names the parent that supplies the literal containing the
rewritten term; the other parent supplies a unit positive equality. Both parent
substitutions are applied before the ground clause theorem is used. -/
structure SuperpositionInfo where
  substitutions : Array ParentSubstitution
  rewrittenLiteral : LiteralRef
deriving Repr, BEq

/-- Parent-local substitutions printed for forward demodulation.

`rewrittenLiteral` identifies the literal in the parent being simplified.
The other parent supplies the unit positive equality. Vampire prints an
explicit empty substitution record when a parent retains its conclusion
variables unchanged. The literal reference is useful even though this backend
rewrites every occurrence: it prevents us from silently reversing the two
proof parents and makes the exact certificate occurrence visible in the trace. -/
structure ForwardDemodulationInfo where
  substitutions : Array ParentSubstitution
  rewrittenLiteral : LiteralRef
deriving Repr, BEq

/-- Explicit rewrite direction and equality occurrence in Vampire replay. -/
structure CertifiedRewriteInfo where
  substitutions : Array ParentSubstitution
  rewrittenLiterals : Array LiteralRef
  equality : LiteralRef
  fromTerm : MetadataTerm
  toTerm : MetadataTerm
  constraints : Array MetadataTerm := #[]
  /-- Zero-based non-overlapping matching occurrence in the selected literal.
  Absent for the legacy replacement-of-all-matches certificate. -/
  occurrence? : Option Nat := none
deriving Repr, BEq

/-- A fresh nullary proposition introduced by an AVATAR definition node.

Vampire prints these nodes with an internal `introduced(definition, ...)`
source rather than an ordinary inference record. `Replay` normalizes that
source to the synthetic rule name `avatar_definition`, while retaining the
certified fresh symbol here. -/
structure AvatarDefinitionInfo where
  symbol : String
deriving Repr, BEq

/-- A fresh predicate introduced by Vampire's formula naming
(`predicate_definition_introduction`).  Unlike an AVATAR component the symbol
takes arguments: the free variables of the named subformula. -/
structure PredicateDefinitionInfo where
  symbol : String
deriving Repr, BEq

/-- One source-clause variable assignment certified by
`avatar_split_clause`'s `post_rewrite_instantiation` annotation.

`arg(f148, X3)`, for example, denotes the value bound for `X3` when the
component defined by `f148` is expanded.  It is not a first-order term in the
TPTP signature; it names a binder created locally by the AVATAR definition.
The reconstruction handler resolves that name after prenexing the expanded
target. -/
structure AvatarSplitBinding where
  /-- The leading universal variable of the principal source clause. -/
  sourceVariable : String
  /-- Proof-DAG name of the AVATAR definition that supplies its value. -/
  definitionParent : String
  /-- Binder spelling within that definition's right-hand side. -/
  definitionVariable : String
deriving Repr, BEq

/-- The variable-recovery part of Vampire's extended AVATAR split
certificate.  The annotation is optional for simple splits, but is required
when the expanded definitions induce a non-identity universal-binder order. -/
structure AvatarSplitInfo where
  bindings : Array AvatarSplitBinding
deriving Repr, BEq

/-- One explicit replacement in Vampire's `skolemize` annotation.

For example, `skolemize(X1, sK0(X0))` says that the original existential
variable `X1` is represented by the fresh function `sK0`.  The function's
arguments are recorded independently because `exists_prenex` can move the
existential binders into a different order before Lean chooses their values. -/
structure SkolemBinding where
  /-- Name of the existential variable eliminated by this step. -/
  existentialVariable : String
  /-- Name of the fresh TPTP Skolem constant or function. -/
  symbol : String
  /-- Universally quantified variables supplied to the Skolem function. -/
  arguments : Array String
deriving Repr, BEq

/-- The complete certificate fragment emitted by one Vampire `skolemize`
step.  Vampire can introduce several fresh symbols together, so retaining all
bindings is essential: the prenexed Lean proof is unpacked in the order
computed from the parent formula, rather than in an accidental annotation
order. -/
structure SkolemizationInfo where
  bindings : Array SkolemBinding
deriving Repr, BEq

/-- A parent reference in the proof DAG. -/
structure ParentRef where
  /-- Name used by a child node to look up the previously replayed DAG node. -/
  name : String
deriving Repr, BEq

/-- Parser information attached to an inference node.  `info` is retained for
rules that have not received a dedicated decoder yet. -/
structure Inference where
  /-- Vampire's rule name, for example `resolution` or `cnf_transformation`. -/
  rule : String
  /-- Generic useful-information entries following the rule name. -/
  info : Array MetadataTerm
  /-- The proof-DAG parents in the order reported by Vampire. -/
  parents : Array ParentRef
deriving Repr, BEq

end VampireHammer.Backend
