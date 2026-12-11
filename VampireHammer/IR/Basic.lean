import Lean

/-!
# Polymorphic simply typed IR

The intermediate representation between Lean and TPTP. It is a rank-1
polymorphic simply typed lambda calculus, in the style of HOL and TPTP's
TH1/TF1:

* types are type variables, `Prop`, applied type constructors and function
  types;
* declared constants take explicit type arguments;
* facts may quantify over type variables, in prenex position only.

The IR has no dependent types and no proof terms. Every declared symbol carries
an `Interp`, which says how to rebuild its Lean meaning. Proofs are never
reflected into the IR; replay produces ordinary Lean proofs over the
interpreted statements (see `IR/Interpret.lean`).
-/

namespace VampireHammer.IR

open Lean

/-- IR types. `var i` is the `i`-th type parameter of the enclosing
declaration or fact. -/
inductive Ty where
  | var (index : Nat)
  /-- The type of propositions, `$o` in TPTP. -/
  | prop
  /-- A declared type constructor applied to type arguments. -/
  | con (id : Nat) (args : List Ty)
  | arrow (dom cod : Ty)
  deriving Inhabited, BEq, Hashable, Repr

namespace Ty

/-- Substitute type variable `i` by `σ[i]`; variables outside `σ` are kept. -/
def subst (σ : Array Ty) : Ty → Ty
  | .var i => σ[i]?.getD (.var i)
  | .prop => .prop
  | .con c args => .con c (args.map (subst σ))
  | .arrow d c => .arrow (subst σ d) (subst σ c)

/-- Curried function type `args₁ → … → argsₙ → result`. -/
def arrows (args : List Ty) (result : Ty) : Ty :=
  args.foldr .arrow result

/-- Split a curried function type into its domains and final codomain. -/
def unArrows : Ty → List Ty × Ty
  | .arrow d c =>
    let (args, result) := unArrows c
    (d :: args, result)
  | t => ([], t)

/-- Whether any type variable occurs in the type. -/
def hasVar : Ty → Bool
  | .var _ => true
  | .prop => false
  | .con _ args => args.attach.any fun ⟨a, _⟩ => hasVar a
  | .arrow d c => hasVar d || hasVar c

/-- Whether the type is a first-order individual sort: no `Prop` and no
function type, also not inside constructor arguments. -/
def isFirstOrderSort : Ty → Bool
  | .var _ => true
  | .prop => false
  | .con _ args => args.attach.all fun ⟨a, _⟩ => isFirstOrderSort a
  | .arrow .. => false

end Ty

/-- Logical constants with a fixed meaning. The polymorphic ones (`eq`, `all`,
`ex`, `ite`) take exactly one type argument. -/
inductive Builtin where
  | true | false | not | and | or | imp | iff
  | eq | all | ex | ite
  deriving Inhabited, BEq, Hashable, Repr, DecidableEq

namespace Builtin

def tyParams : Builtin → Nat
  | .eq | .all | .ex | .ite => 1
  | _ => 0

/-- The type schema of a built-in, in terms of `Ty.var 0`. -/
def type : Builtin → Ty
  | .true | .false => .prop
  | .not => .arrow .prop .prop
  | .and | .or | .imp | .iff => .arrow .prop (.arrow .prop .prop)
  | .eq => .arrow (.var 0) (.arrow (.var 0) .prop)
  | .all | .ex => .arrow (.arrow (.var 0) .prop) .prop
  | .ite => .arrow .prop (.arrow (.var 0) (.arrow (.var 0) (.var 0)))

def arity (b : Builtin) : Nat := b.type.unArrows.1.length

end Builtin

/-- IR terms, with de Bruijn indices for bound variables. Quantifiers are the
built-ins `all`/`ex` applied to a `lam`, as in HOL. -/
inductive Tm where
  | bvar (index : Nat)
  /-- A declared constant instantiated at type arguments. -/
  | const (id : Nat) (tyArgs : List Ty)
  | builtin (b : Builtin) (tyArgs : List Ty)
  | app (fn arg : Tm)
  | lam (ty : Ty) (body : Tm)
  deriving Inhabited, BEq, Hashable, Repr

namespace Tm

def mkAppN (fn : Tm) (args : Array Tm) : Tm :=
  args.foldl .app fn

def mkAppList (fn : Tm) (args : List Tm) : Tm :=
  args.foldl .app fn

/-- Split an application spine into its head and arguments. -/
def getAppFnArgs (t : Tm) : Tm × Array Tm :=
  go t #[]
where
  go : Tm → Array Tm → Tm × Array Tm
    | .app f a, args => go f (args.push a)
    | t, args => (t, args.reverse)

/-- Lift loose bound variables at or above `cutoff` by `shift`. -/
def lift (shift : Nat) (cutoff : Nat := 0) : Tm → Tm
  | .bvar i => if i ≥ cutoff then .bvar (i + shift) else .bvar i
  | .app f a => .app (lift shift cutoff f) (lift shift cutoff a)
  | .lam ty b => .lam ty (lift shift (cutoff + 1) b)
  | t => t

/-- Substitute type variables throughout a term. -/
def substTy (σ : Array Ty) : Tm → Tm
  | .const c tys => .const c (tys.map (Ty.subst σ))
  | .builtin b tys => .builtin b (tys.map (Ty.subst σ))
  | .app f a => .app (substTy σ f) (substTy σ a)
  | .lam ty b => .lam (ty.subst σ) (substTy σ b)
  | t => t

/-- Eta-expand a built-in head applied to `args` up to its full arity.
`args` are given in the current scope; they are lifted under the new binders. -/
def etaBuiltin (b : Builtin) (tys : List Ty) (args : Array Tm) : Tm :=
  let domains := (b.type.subst tys.toArray).unArrows.1
  let missing := domains.drop args.size
  let n := missing.length
  let lifted := args.map (lift n)
  let fresh := (List.range n).reverse.map Tm.bvar
  let body := mkAppList (mkAppN (.builtin b tys) lifted) fresh
  missing.foldr (fun ty body => .lam ty body) body

/-- Normalize built-in occurrences so that every built-in is fully applied and
every quantifier is applied to a `lam`. Printers rely on this shape. -/
partial def etaBuiltins (t : Tm) : Tm :=
  let (head, args) := t.getAppFnArgs
  let args := args.map etaBuiltins
  match head with
  | .builtin b tys =>
    if args.size < b.arity then
      etaBuiltins (etaBuiltin b tys args)
    else
      let args := match b, tys, args[0]? with
        | .all, [ty], some p | .ex, [ty], some p =>
          match p with
          | .lam .. => args
          | _ => args.set! 0 (.lam ty (.app (lift 1 0 p) (.bvar 0)))
        | _, _, _ => args
      mkAppN head args
  | .lam ty body => mkAppN (.lam ty (etaBuiltins body)) args
  | _ => mkAppN head args

end Tm

/-- How a declared symbol is mapped back to Lean.

`value` takes the declaration's type parameters as its leading explicit
arguments. The universe parameters in `levelParams` are re-inferred for every
use from the Lean types of the type arguments; a parameter that the arguments
do not determine keeps its original name. -/
structure Interp where
  levelParams : List Name := []
  value : Expr
  /-- Trailing parameters of `value` that the IR does not record: instance
  arguments of an instance-erased sort (`vampire.irEraseInstanceSorts`).
  Interpretation fills them with metavariables, for unification to assign. -/
  erased : Nat := 0
  deriving Inhabited

/-- The instance arguments of the instance-erased sorts in a type
(`vampire.irEraseInstanceSorts`), which the IR type itself does not record:
for each such occurrence `.con c args`, in the order of a left-to-right
traversal, the IR terms of its erased instances. A term's bound variables are
the arguments of the enclosing arrows, innermost `0`, so the annotations make
the type a dependent function type: `Group(G) → MulAction(G, A){toMonoid(#0)}`. -/
abbrev Annotations := Array (Ty × List Tm)

structure TyConDecl where
  /-- Readable hint used in TPTP names and diagnostics. -/
  name : String
  arity : Nat
  interp : Interp
  /-- The IR sorts of the erased instance parameters (`interp.erased` of them),
  over the type parameters, each in the scope of the earlier ones, and their
  annotations (as a curried type ending in `prop`). -/
  erasedTypes : List Ty := []
  erasedAnnotations : Annotations := #[]
  deriving Inhabited

structure ConstDecl where
  /-- Readable hint used in TPTP names and diagnostics. -/
  name : String
  tyParams : Nat
  /-- Type schema in terms of `Ty.var 0 … Ty.var (tyParams - 1)`. -/
  type : Ty
  /-- The Lean meaning. `none` for a symbol introduced by the prover (such as
  a Skolem function), which replay binds before interpreting terms using it. -/
  interp : Option Interp
  /-- Reification hid an application inside this symbol. -/
  opaqueApplication : Bool := false
  /-- The instances of the erased sorts in `type` (`Annotations`). -/
  annotations : Annotations := #[]
  deriving Inhabited

structure Signature where
  tycons : Array TyConDecl := #[]
  consts : Array ConstDecl := #[]
  /-- The instances of the ground occurrences of instance-erased sorts
  (`vampire.irEraseInstanceSorts`), by sort and type arguments, as closed IR
  terms: `none` when two occurrences differ. Replay uses them for the
  occurrences that no annotation covers. -/
  groundInstances : Std.HashMap (Nat × List Ty) (Option (List Tm)) := {}
  deriving Inhabited

inductive Role where
  | axiom
  | negatedConjecture
  /-- A law of a datatype the problem declares (`IR/Datatypes.lean`): never
  rendered, but bound during replay, where the handlers of Vampire's datatype
  inferences use it. -/
  | law
  /-- An ordinary axiom that connects a datatype's constructors to the
  problem's spelling of its values (`0 = Nat.zero`), rendered only where the
  datatype is declared. -/
  | bridge
  deriving Inhabited, BEq, Repr

/-- A closed IR formula, possibly schematic in prenex type parameters. -/
structure Fact where
  name : Name
  role : Role
  /-- Lean binder names and sorts of the prenex type parameters, outermost
  first. The sorts are closed (`Sort u`/`Type u`). -/
  tyParams : Array (Name × Expr) := #[]
  body : Tm
  /-- The Lean statement this fact was reified from. -/
  statement : Expr
  /-- A proof of `statement`, when one is available. The negated conjecture
  has none. -/
  proof? : Option Expr := none
  deriving Inhabited

/-- A type constructor that the first-order dialects declare as a datatype
(a `datatype` unit, a Vampire extension of TPTP), with its constructors in
declaration order. Each constructor `cᵢ` takes the type constructor's
parameters as its type parameters, in order, and returns `tycon(T₀, …)`. -/
structure Datatype where
  tycon : Nat
  ctors : Array Nat
  deriving Inhabited, BEq, Repr

structure Problem where
  sig : Signature := {}
  facts : Array Fact := #[]
  /-- Datatypes to declare, found by `Datatypes.detect` before rendering. -/
  datatypes : Array Datatype := #[]
  deriving Inhabited

end VampireHammer.IR
