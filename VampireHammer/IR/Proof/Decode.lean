import VampireHammer.IR.Check
import VampireHammer.IR.TPTP
import VampireHammer.IR.Proof.Syntax
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Decoding Vampire proofs into the IR

The second stage of proof decoding. `Raw` items from `IR/Proof/Syntax.lean`
are resolved against the reverse name tables of the rendered problem
(`Output.sorts`, `Output.symbols`) and typed while they are built:

* every step formula becomes a closed, well-typed IR formula of type `Prop`;
* leading `$tType` binders become the step's type parameters (rank 1, as
  everywhere in the IR); a type quantifier anywhere else is rejected, except
  in the component of an AVATAR split, which is decoded as a sentence of its
  own (`Step.avatarComponent?`);
* symbols that Vampire declares itself (Skolem functions, definitions, AVATAR
  components, …) become constants without a Lean interpretation, recorded in
  `DecodedProof.symbols`. Replay binds them;
* an input step is linked to the problem fact it restates;
* steps are ordered so that parents precede children.

Rule certificates stay in the shared `Inference` representation.
-/

namespace VampireHammer.IR.Proof

open VampireHammer.Backend (Inference MetadataTerm)

/-- One node of Vampire's AVATAR SAT trail: a clause over split atoms. -/
structure SatNode where
  name : String
  formula : Tm
  parents : Array String
  rule : String
  deriving Inhabited

/-- The SAT sub-proof behind an `avatar_sat_refutation` step: its internal
nodes in file order and the root (the refuted node). -/
structure SatTrail where
  root : String
  nodes : Array SatNode
  deriving Inhabited

/-- A decoded proof step. -/
structure Step where
  name : String
  role : String
  /-- Printed names of the leading type binders; `Ty.var i` is `tyParams[i]`. -/
  tyParams : Array String := #[]
  /-- Leading universal term binders after the type parameters, outermost
  first, with their printed names. Unifiers in certificates refer to them. -/
  binders : Array (String × Ty) := #[]
  /-- Names below the leading prefix, in CNF traversal order. -/
  nestedCnfBinders : Array String := #[]
  /-- The step's formula. Closed apart from the type parameters; the leading
  `binders` are still quantifiers in it. -/
  formula : Tm
  parents : Array String := #[]
  /-- For an input step, the index of the problem fact it restates. -/
  fact? : Option Nat := none
  inference? : Option Inference := none
  /-- Whether the step is in the clause phase (from the first
  `cnf_transformation` on, in file order). -/
  clausePhase : Bool := false
  /-- Existentially bound variable names, outer-to-inner, left-to-right. -/
  existentials : Array String := #[]
  /-- For an `avatar_definition` step `spl ↔ component`, the leading universal
  binders of the component. `avatar_split_clause` certificates refer to them
  as `arg(definition, variable)`. -/
  componentBinders : Array (String × Ty) := #[]
  /-- For an `avatar_definition` step whose component quantifies over types,
  the component's type binders, in front of `componentBinders`. -/
  componentTyParams : Array String := #[]
  /-- For an `avatar_definition` step whose component quantifies over types:
  the component as a sentence of its own, over `componentTyParams` type
  variables. A type quantifier under `<=>` is outside the rank-1 IR, so
  `formula` is then just the split atom; replay builds `spl ↔ ∀ ᾱ, component`
  in Lean, where it is an ordinary proposition. -/
  avatarComponent? : Option Tm := none
  /-- For the `avatar_sat_refutation` step, the collapsed SAT trail. Its
  parents are then the trail's boundary clauses. -/
  satTrail? : Option SatTrail := none
  deriving Inhabited

/-- A symbol that Vampire introduced. -/
structure ProofSymbol where
  name : String
  /-- Its constant in `DecodedProof.sig`. -/
  const : Nat
  /-- The kind from `new_symbols(kind, [...])`, such as `skolem`, if recorded. -/
  kind? : Option String := none
  /-- The step whose certificate introduces it, if recorded. -/
  introducedBy? : Option String := none
  /-- The rule of that step, such as `avatar_definition`. -/
  rule? : Option String := none
  deriving Inhabited

structure DecodedProof where
  /-- The problem signature extended with the proof symbols, which have no
  interpretation yet. -/
  sig : Signature
  symbols : Array ProofSymbol
  /-- Steps, parents before children. -/
  steps : Array Step
  deriving Inhabited

namespace Decode

private structure Env where
  dialect : Dialect
  sig : Signature
  sorts : Std.HashMap String (Nat × List Ty)
  symbols : Std.HashMap String (Nat × List Ty)
  /-- Type variables in scope; `Ty.var i` is `tyVars[i]`. -/
  tyVars : Array String := #[]
  /-- Term variables in scope, innermost first. -/
  bound : List (String × Ty) := []
  /-- Whether the step is in the clause phase, which starts at the first
  `cnf_transformation` in file order. Clause steps keep the parser's
  left-nested `|` chains; formula steps read them right-associated, as Lean
  does. `&` chains are always right-associated. -/
  clausePhase : Bool := false

private abbrev ResolveM := ReaderT Env (Except String)

private def fail (message : String) : ResolveM α := throw message

/-- Whether a raw type is a kind (`$tType`, `$tType > $tType`, …). -/
def isKind : Raw → Bool
  | .tType => true
  | .arrow d c => isKind d && isKind c
  | _ => false

mutual

private partial def resolveTy (raw : Raw) : ResolveM Ty := do
  let env ← read
  match raw with
  | .prop => return .prop
  | .arrow d c => return .arrow (← resolveTy d) (← resolveTy c)
  | .var n =>
    match env.tyVars.findIdx? (· == n) with
    | some i => return .var i
    | none => fail s!"`{n}` is not a type variable"
  | .sym n => sortApp n []
  | .app (.sym n) args => sortApp n args
  | _ => fail s!"expected a type, got {repr raw}"

private partial def sortApp (name : String) (args : List Raw) : ResolveM Ty := do
  let env ← read
  let some (c, fixed) := env.sorts[name]? | fail s!"unknown sort `{name}`"
  if env.dialect.polymorphic then
    let some decl := env.sig.tycons[c]? | fail s!"unknown type constructor {c}"
    unless decl.arity == args.length do
      fail s!"sort `{name}` expects {decl.arity} arguments, got {args.length}"
    return .con c (← args.mapM resolveTy)
  unless args.isEmpty do fail s!"sort `{name}` takes no arguments in a monomorphic dialect"
  return .con c fixed

end

/-- Apply a typed head to arguments, checking each argument type. -/
private def applyTyped (fn : Tm) (fnTy : Ty) (args : List (Tm × Ty)) : ResolveM (Tm × Ty) := do
  let mut tm := fn
  let mut ty := fnTy
  for (arg, argTy) in args do
    let .arrow d c := ty | fail s!"too many arguments for a term of type {repr fnTy}"
    unless d == argTy do
      fail s!"argument type mismatch: expected {repr d}, got {repr argTy}"
    tm := .app tm arg
    ty := c
  return (tm, ty)

private def builtinTyped (b : Builtin) (tys : List Ty) : Tm × Ty :=
  (.builtin b tys, b.type.subst tys.toArray)

private def expectProp (r : Tm × Ty) (what : String) : ResolveM Tm := do
  unless r.2 == .prop do fail s!"{what} is not a proposition"
  return r.1

/-- Combine two propositions with a TPTP binary connective. -/
private def connective (op : Conn) (a b : Tm) : Tm :=
  let bin (b' : Builtin) (x y : Tm) := Tm.mkAppN (.builtin b' []) #[x, y]
  let neg (x : Tm) := Tm.app (.builtin .not []) x
  match op with
  | .and => bin .and a b
  | .or => bin .or a b
  | .imp => bin .imp a b
  | .revImp => bin .imp b a
  | .iff => bin .iff a b
  | .xor => neg (bin .iff a b)
  | .nor => neg (bin .or a b)
  | .nand => neg (bin .and a b)

mutual

private partial def resolve (raw : Raw) : ResolveM (Tm × Ty) := do
  let env ← read
  match raw with
  | .var n =>
    match env.bound.findIdx? (·.1 == n) with
    | some i => return (.bvar i, env.bound[i]!.2)
    | none =>
      if env.tyVars.contains n then fail s!"type variable `{n}` used as a term"
      fail s!"unbound variable `{n}`"
  | .sym n => applySymbol n []
  | .app head args => resolveApp head args
  | .truth true => return builtinTyped .true []
  | .truth false => return builtinTyped .false []
  | .not a => return (.app (.builtin .not []) (← expectProp (← resolve a) "negated formula"), .prop)
  | .conn op a b =>
    let a ← expectProp (← resolve a) "connective argument"
    let b ← expectProp (← resolve b) "connective argument"
    return (connective op a b, .prop)
  | .chain op members =>
    let members ← members.mapM fun m => do expectProp (← resolve m) "connective argument"
    let some first := members.head? | fail "empty connective chain"
    let leftNested := op == .or && env.clausePhase
    let tm := if leftNested then members.tail.foldl (connective op) first
      else (members.dropLast.foldr (connective op) members.getLast!)
    return (tm, .prop)
  | .eq a b => equation a b false
  | .neq a b => equation a b true
  | .ite c a b =>
    let c ← expectProp (← resolve c) "condition"
    let (a, τ) ← resolve a
    let (b, τ') ← resolve b
    unless τ == τ' do fail "conditional branches have different types"
    return (Tm.mkAppN (.builtin .ite [τ]) #[c, a, b], τ)
  | .quant .all binders body => quantifier .all binders body
  | .quant .ex binders body => quantifier .ex binders body
  | .quant .lam binders body => lambda binders body
  | .quant .tyAll .. => fail "type quantification is only supported in prenex position"
  | .connOp (some op) =>
    let p := Tm.lam .prop (.lam .prop (connective op (.bvar 1) (.bvar 0)))
    return (p, .arrow .prop (.arrow .prop .prop))
  | .connOp none => return builtinTyped .not []
  | .eqOp => fail "unapplied `(=)` needs its argument type"
  | .quantOp _ => fail "unapplied `!!`/`??` needs its argument type"
  | .tType | .prop | .arrow .. => fail s!"type {repr raw} in term position"

private partial def equation (a b : Raw) (negated : Bool) : ResolveM (Tm × Ty) := do
  let (a, τ) ← resolve a
  let (b, τ') ← resolve b
  unless τ == τ' do fail s!"equation between types {repr τ} and {repr τ'}"
  let eq := Tm.mkAppN (.builtin .eq [τ]) #[a, b]
  return (if negated then .app (.builtin .not []) eq else eq, .prop)

private partial def applySymbol (name : String) (args : List Raw) : ResolveM (Tm × Ty) := do
  let env ← read
  let some (c, fixed) := env.symbols[name]? |
    if env.sorts.contains name then fail s!"sort `{name}` in term position"
    else fail s!"unknown symbol `{name}`"
  let some decl := env.sig.consts[c]? | fail s!"unknown constant {c}"
  let k := if env.dialect.polymorphic then decl.tyParams else 0
  unless args.length ≥ k do
    fail s!"`{name}` expects {k} type arguments, got {args.length} arguments"
  -- Vampire can print type-applied constants without parentheses around
  -- either side of an equation. The parser reads `c @ τ != d @ σ` as
  -- `c @ (τ != d) @ σ`. Split after the last type argument and attach the
  -- remaining application arguments to the right-hand side.
  if k > 0 then
    let equation? : Option (Raw × Raw × Bool) := match args[k - 1]? with
      | some (.eq τ s) => some (τ, s, false)
      | some (.neq τ s) => some (τ, s, true)
      | _ => none
    if let some (τ, s, negated) := equation? then
      if ← isTypeArgument τ then
        let rhs := match args.drop k with
          | [] => s
          | rest => .app s rest
        return ← equation (.app (.sym name) (args.take (k - 1) ++ [τ])) rhs negated
  let tys ← if env.dialect.polymorphic then (args.take k).mapM resolveTy else pure fixed
  let rest ← (← regroupTypeArguments (args.drop k)).mapM resolve
  applyTyped (.const c tys) (decl.type.subst tys.toArray) rest

/-- The number of type parameters of a polymorphic symbol, or 0. -/
private partial def symbolTyParams (name : String) : ResolveM Nat := do
  let env ← read
  unless env.dialect.polymorphic do return 0
  let some (c, _) := env.symbols[name]? | return 0
  return (env.sig.consts[c]?.map (·.tyParams)).getD 0

/-- Whether `raw`, in argument position, can only be a type. -/
private partial def isTypeArgument (raw : Raw) : ResolveM Bool := do
  let env ← read
  match raw with
  | .prop | .arrow .. => return true
  | .var n => return env.tyVars.contains n && !env.bound.any (·.1 == n)
  | .sym n | .app (.sym n) _ => return env.sorts.contains n && !env.symbols.contains n
  | _ => return false

/-- Vampire's THF proof output flattens a polymorphic constant applied only to
types when it is an argument: `f @ c @ τ @ x` for `f @ (c @ τ) @ x`. A rank-1
term argument is never a type, so a type after a constant that lacks type
arguments is one of that constant's: give each such constant the types that
follow it. Arguments that decode as they are stay unchanged. -/
private partial def regroupTypeArguments (args : List Raw) : ResolveM (List Raw) := do
  match args with
  | [] => return []
  | arg :: rest =>
    let (head, given) := match arg with
      | .sym n => (some n, [])
      | .app (.sym n) given => (some n, given)
      | _ => (none, [])
    let some name := head | return arg :: (← regroupTypeArguments rest)
    let k ← symbolTyParams name
    -- Only complete a prefix of type arguments.
    unless ← given.allM isTypeArgument do return arg :: (← regroupTypeArguments rest)
    let mut missing := k - min k given.length
    let mut taken : Array Raw := #[]
    let mut remaining := rest
    while missing > 0 do
      match remaining with
      | next :: more =>
        if ← isTypeArgument next then
          taken := taken.push next
          remaining := more
          missing := missing - 1
        else break
      | [] => break
    if taken.isEmpty then return arg :: (← regroupTypeArguments rest)
    let regrouped := Raw.app (.sym name) (given ++ taken.toList)
    return regrouped :: (← regroupTypeArguments remaining)

private partial def resolveApp (head : Raw) (args : List Raw) : ResolveM (Tm × Ty) := do
  match head, args with
  -- With a grouped left operand the parser can put an unparenthesized
  -- right operand's arguments outside the equality: `(a) != c @ τ` reads
  -- as `((a) != c) @ τ`. A proposition cannot itself take term arguments.
  | .eq a b, _ :: _ => equation a (.app b args) false
  | .neq a b, _ :: _ => equation a (.app b args) true
  | .sym n, _ => applySymbol n args
  | .connOp (some op), [a, b] => resolve (.conn op a b)
  | .connOp none, [a] => resolve (.not a)
  | .eqOp, [a, b] => resolve (.eq a b)
  -- `(=) @ a`, as left by η-reduction of `λ y. a = y`: the type is `a`'s.
  | .eqOp, a :: rest =>
    let (a, τ) ← resolve a
    applyTyped (.app (.builtin .eq [τ]) a) (.arrow τ .prop) (← rest.mapM resolve)
  | .quantOp q, [p] | .quantOp q, [_, p] =>
    let (p, pTy) ← resolve p
    let .arrow τ .prop := pTy | fail "`!!`/`??` expects a predicate"
    let b := if q == .all then Builtin.all else .ex
    return (.app (.builtin b [τ]) p, .prop)
  | _, _ =>
    let (fn, fnTy) ← resolve head
    applyTyped fn fnTy (← (← regroupTypeArguments args).mapM resolve)

/-- Bind `binders` (outermost first) as term variables and run `k`. -/
private partial def withBinders (binders : List (String × Raw))
    (k : List Ty → ResolveM (Tm × Ty)) (acc : List Ty := []) : ResolveM (Tm × Ty) := do
  match binders with
  | [] => k acc.reverse
  | (name, rawTy) :: rest =>
    if rawTy matches .tType then
      fail s!"type variable `{name}` is not bound in prenex position"
    let ty ← resolveTy rawTy
    withReader (fun env => { env with bound := (name, ty) :: env.bound })
      (withBinders rest k (ty :: acc))

private partial def quantifier (q : Builtin) (binders : List (String × Raw)) (body : Raw) :
    ResolveM (Tm × Ty) :=
  withBinders binders fun tys => do
    let body ← expectProp (← resolve body) "quantified body"
    return (tys.foldr (fun ty body => .app (.builtin q [ty]) (.lam ty body)) body, .prop)

private partial def lambda (binders : List (String × Raw)) (body : Raw) : ResolveM (Tm × Ty) :=
  withBinders binders fun tys => do
    let (body, bodyTy) ← resolve body
    return (tys.foldr .lam body, Ty.arrows tys bodyTy)

end

/-- The type of a symbol that Vampire used without declaring it, read off the
step that defines it: `name(x̄) <=> φ` makes it `$o`-valued, `name(x̄) = t`
gives it the type of `t`, and the arguments give its domains. Only
monomorphic symbols are inferred. -/
partial def inferDeclaration (name : String) (raw : Raw) : ResolveM (Option Ty) := do
  let arguments? : Raw → Option (List Raw)
    | .sym n => if n == name then some [] else none
    | .app (.sym n) args => if n == name then some args else none
    | _ => none
  let site (side : Raw) (result : ResolveM Ty) : ResolveM (Option Ty) := do
    let some args := arguments? side | return none
    try
      let domains ← args.mapM fun arg => do return (← resolve arg).2
      return some (Ty.arrows domains (← result))
    catch _ => return none
  let firstOf (raws : List Raw) : ResolveM (Option Ty) := do
    for r in raws do
      if let some ty ← inferDeclaration name r then return some ty
    return none
  -- In formula position the symbol is a predicate: a naming definition's
  -- `φ | ~ sP2` (TF0/TF1, where Vampire does not declare `sP2`).
  let formulas (raws : List Raw) : ResolveM (Option Ty) := do
    for r in raws do
      if let some ty ← site r (pure .prop) then return some ty
      if let some ty ← inferDeclaration name r then return some ty
    return none
  match raw with
  | .quant .tyAll .. => return none
  | .quant q binders body =>
    let mut bound := (← read).bound
    for (n, t) in binders do
      if t matches .tType then return none
      bound := (n, ← resolveTy t) :: bound
    withReader (fun e => { e with bound })
      (if q == .lam then inferDeclaration name body else formulas [body])
  | .conn _ a b => formulas [a, b]
  | .eq a b | .neq a b =>
    if let some ty ← site a (do return (← resolve b).2) then return some ty
    if let some ty ← site b (do return (← resolve a).2) then return some ty
    firstOf [a, b]
  | .chain _ members => formulas members
  | .not a => formulas [a]
  | .ite c a b =>
    -- The branches may be terms.
    if let some ty ← formulas [c] then return some ty
    firstOf [a, b]
  | _ => return none

/-- Split the `$tType` binders of the leading universal prefix off a formula.

Vampire does not always print them first: a polymorphic definition can read
`! [X1 : l(X0), X0 : $tType, X2 : l(X0)] : …`. Types never depend on terms
(rank 1), so type quantifiers commute with term quantifiers, and all of them
become the step's type parameters. The term binders keep their order.

TODO: workaround for Vampire's current proof printing, which is expected to
print type binders first. Once it does, accept only leading `$tType` binders
again and reject the rest, rather than reordering what Vampire printed. -/
private partial def peelTypeParams (raw : Raw) : Array String × Raw :=
  let (types, blocks, body) := prefixBlocks raw #[] #[]
  let rebuilt := blocks.foldr (fun block body =>
    if block.isEmpty then body else .quant .all block body) body
  (types, rebuilt)
where
  prefixBlocks (raw : Raw) (types : Array String) (blocks : Array (List (String × Raw))) :
      Array String × Array (List (String × Raw)) × Raw :=
    match raw with
    | .quant .all binders body =>
      let (typeBinders, termBinders) := binders.partition (·.2 matches .tType)
      prefixBlocks body (types ++ (typeBinders.map (·.1)).toArray) (blocks.push termBinders)
    | _ => (types, blocks, raw)

/-- The leading universal term binders of a formula. -/
private partial def leadingBinders (raw : Raw) : ResolveM (Array (String × Ty)) := do
  match raw with
  | .quant .all binders body =>
    let here ← binders.toArray.mapM fun (name, ty) => return (name, ← resolveTy ty)
    return here ++ (← leadingBinders body)
  | _ => return #[]

/-- Names of the universal binders OldCNF can visit while extracting a clause.
Leave quantifiers under other connectives alone. -/
private partial def cnfBinderNames : Raw → Array String
  | .quant .all binders body => (binders.map Prod.fst).toArray ++ cnfBinderNames body
  | .conn op left right =>
    if op == .and || op == .or then cnfBinderNames left ++ cnfBinderNames right else #[]
  | .chain op members =>
    if op == .and || op == .or then
      members.foldl (fun names member => names ++ cnfBinderNames member) #[]
    else #[]
  | _ => #[]

/-- Decode a step formula: type parameters, leading binders and the formula. -/
def formula (raw : Raw) : ResolveM (Array String × Array (String × Ty) × Tm) := do
  let (tyParams, raw) := peelTypeParams raw
  withReader (fun env => { env with tyVars := tyParams, bound := [] }) do
    let tm ← expectProp (← resolve raw) "step formula"
    return (tyParams, ← leadingBinders raw, tm)

/-- Peel `!>[…]:` off a declared type. -/
private def typeSchema (raw : Raw) : ResolveM (Array String × Raw) := do
  match raw with
  | .quant .tyAll binders body =>
    for (name, kind) in binders do
      unless kind matches .tType do fail s!"type parameter `{name}` is not of kind $tType"
    return ((binders.map (·.1)).toArray, body)
  | _ => return (#[], raw)

/-- The declaration of a symbol that Vampire introduced. -/
def declaration (name : String) (type : Raw) : ResolveM ConstDecl := do
  let (params, body) ← typeSchema type
  let ty ← withReader (fun e => { e with tyVars := params }) (resolveTy body)
  return { name, tyParams := params.size, type := ty, interp := none }

/-- `new_symbols(kind, [names])` entries of a step certificate. -/
def newSymbols (inference : Inference) : Array (String × String) :=
  inference.info.foldl (init := #[]) fun acc entry =>
    match entry with
    | .application "new_symbols" #[.atom kind, .list names] =>
      acc ++ names.filterMap fun | .atom n => some (n, kind) | _ => none
    | _ => acc

/-- Order steps so that every parent precedes its children, keeping file order
otherwise. Unknown parents are left for replay to report. -/
def parentsFirst (steps : Array Step) : Except String (Array Step) := do
  let mut byName : Std.HashMap String Step := {}
  for step in steps do
    if byName.contains step.name then throw s!"duplicate proof step `{step.name}`"
    byName := byName.insert step.name step
  let mut emitted : Std.HashSet String := {}
  let mut active : Std.HashSet String := {}
  let mut ordered := #[]
  for root in steps do
    -- `true` marks the exit of a node whose parents are emitted.
    let mut stack : List (Step × Bool) := [(root, false)]
    while true do
      let (current, leaving) :: rest := stack | break
      stack := rest
      if leaving then
        active := active.erase current.name
        emitted := emitted.insert current.name
        ordered := ordered.push current
        continue
      if emitted.contains current.name then continue
      if active.contains current.name then
        throw s!"cycle in proof dependencies at step `{current.name}`"
      active := active.insert current.name
      stack := (current, true) :: stack
      for parent in current.parents.reverse do
        if emitted.contains parent then continue
        if let some parent := byName[parent]? then stack := (parent, false) :: stack
  return ordered

end Decode

namespace Decode

/-- Whether a raw formula is a split atom or its negation. -/
private def isAvatarLiteral (avatar : Std.HashSet String) : Raw → Bool
  | .sym n | .not (.sym n) => avatar.contains n
  | _ => false

/-- Vampire groups the AVATAR tail, e.g. `(∀ X, C) | (¬spl1 | spl2)`.
Expose every outer disjunct before separating the split atoms. Otherwise
resolution and superposition see the quantified clause as one ground literal
and lose the variables named by their substitutions. -/
private partial def disjunctsOf (raw : Raw) : List Raw :=
  go raw []
where
  go (node : Raw) (tail : List Raw) : List Raw :=
    match node with
    | .chain .or members => members.foldr go tail
    | .conn .or a b => go a (go b tail)
    | _ => node :: tail

/-- Vampire prints a quantified A-clause as `(! [X̄] : C) | avatarLiterals`.
Rewrite it to `! [X̄] : (C | avatarLiterals)`, right-associated, as the
lean-auto decoder does, so that the clause has leading binders and one literal
list. Other formulas are unchanged. -/
def normalizeAClause (avatar : Std.HashSet String) (raw : Raw) : Raw :=
  let pieces := disjunctsOf raw
  if pieces.length < 2 || !pieces.any (isAvatarLiteral avatar) then raw else
  let (atoms, regular) := pieces.partition (isAvatarLiteral avatar)
  match regular with
  | [.quant .all binders body] =>
    let literals := disjunctsOf body ++ atoms
    let clause := literals.dropLast.foldr (Raw.conn .or) literals.getLast!
    .quant .all binders clause
  | _ => raw

/-- Walk back from an `avatar_sat_refutation` parent to the clauses where
Vampire entered its SAT solver. Ordinary `sat_conversion`s are internal and
expose their parents as the boundary; an annotated (EUF) conversion is itself
the boundary. Returns the internal nodes and the boundary. -/
private partial def satBoundary (byName : Std.HashMap String Step) (pending : List String)
    (seen internal : Std.HashSet String) (boundary : Array String) :
    Std.HashSet String × Array String :=
  match pending with
  | [] => (internal, boundary)
  | name :: rest =>
    if seen.contains name then satBoundary byName rest seen internal boundary else
    let seen := seen.insert name
    match byName[name]? with
    | none => satBoundary byName rest seen internal boundary
    | some step =>
      if step.inference?.any (·.rule == "sat_conversion") then
        if step.inference?.any (·.hasAvatarMap) then
          satBoundary byName rest seen internal (boundary.push name)
        else
          satBoundary byName rest seen (internal.insert name) (boundary ++ step.parents)
      else
        satBoundary byName (step.parents.toList ++ rest) seen (internal.insert name) boundary

/-- Collapse the AVATAR SAT sub-proof into the final `avatar_sat_refutation`
step: its parents become the boundary clauses, and the internal SAT nodes
move into its `satTrail?`, an untrusted hint the backend checks. -/
def collapseSatTrail (steps : Array Step) : Array Step := Id.run do
  let some final := steps.find? (·.inference?.any (·.rule == "avatar_sat_refutation"))
    | return steps
  let byName := steps.foldl (fun m step => m.insert step.name step) {}
  let (internal, boundary) := satBoundary byName final.parents.toList {} {} #[]
  if boundary.isEmpty then return steps
  let nodes := steps.filterMap fun step =>
    if internal.contains step.name then
      some { name := step.name, formula := step.formula, parents := step.parents
             rule := (step.inference?.map (·.rule)).getD "" }
    else none
  let trail? := final.parents[0]?.map fun root => { root, nodes }
  return steps.filterMap fun step =>
    if internal.contains step.name then none
    else if step.name == final.name then
      let parents := boundary.map fun name => ({ name } : VampireHammer.Backend.ParentRef)
      let inference? := step.inference?.map fun i => { i with parents }
      some { step with parents := boundary, inference?, satTrail? := trail? }
    else some step

end Decode

open Decode in
/-- Decode the items of a Vampire proof of `problem`, rendered as `output`. -/
def decodeItems (problem : Problem) (output : Output) (items : Array Item) :
    Except String DecodedProof := do
  let mut sig := problem.sig
  let mut sorts : Std.HashMap String (Nat × List Ty) := {}
  for (name, c, args) in output.sorts do sorts := sorts.insert name (c, args)
  let mut symbols : Std.HashMap String (Nat × List Ty) := {}
  for (name, c, tys) in output.symbols do symbols := symbols.insert name (c, tys)
  let facts : Std.HashMap String Nat := output.facts.foldl (fun m (n, i) => m.insert n i) {}
  -- Where the certificates say symbols come from.
  let mut origins : Std.HashMap String (String × String × String) := {}
  for item in items do
    if let .formula step _ _ ann := item then
      if let some inference := ann.inference? then
        for (symbol, kind) in newSymbols inference do
          origins := origins.insert symbol (kind, step, inference.rule)
  -- Declarations: everything Vampire did not get from the problem.
  let mut proofSymbols := #[]
  for item in items do
    let .declaration name type := item | continue
    if sorts.contains name || symbols.contains name then continue
    if isKind type then throw s!"Vampire declared a new sort `{name}`, which the IR cannot interpret"
    let env : Env := { dialect := output.dialect, sig, sorts, symbols }
    let decl ← (declaration name type).run env |>.mapError (s!"declaration of `{name}`: " ++ ·)
    let id := sig.consts.size
    sig := { sig with consts := sig.consts.push decl }
    -- Proof symbols are declared once, so they carry no fixed instance.
    symbols := symbols.insert name (id, [])
    let origin? := origins[name]?
    proofSymbols := proofSymbols.push
      { name, const := id, kind? := origin?.map (·.1), introducedBy? := origin?.map (·.2.1)
        rule? := origin?.map (·.2.2) }
  -- AVATAR split atoms are not declared: they are propositions.
  let mut avatar : Std.HashSet String := {}
  for item in items do
    let .formula step _ _ ann := item | continue
    let some inference := ann.inference? | continue
    unless inference.rule == "avatar_definition" do continue
    for (name, kind) in newSymbols inference do
      avatar := avatar.insert name
      if symbols.contains name then continue
      let id := sig.consts.size
      let decl : ConstDecl := { name, tyParams := 0, type := .prop, interp := none }
      sig := { sig with consts := sig.consts.push decl }
      symbols := symbols.insert name (id, [])
      proofSymbols := proofSymbols.push
        { name, const := id, kind? := some kind, introducedBy? := some step
          rule? := some inference.rule }
  -- Symbols that Vampire introduces without declaring them, such as a FOOL
  -- conditional's name: infer the type from the step that defines them.
  for item in items do
    let .formula step _ raw ann := item | continue
    let some inference := ann.inference? | continue
    for (name, kind) in newSymbols inference do
      if symbols.contains name then continue
      let env : Env := { dialect := output.dialect, sig, sorts, symbols }
      let (tyParams, body) := peelTypeParams raw
      let type? ← (withReader (fun e => { e with tyVars := tyParams }) (inferDeclaration name body)).run env
        |>.mapError (s!"declaration of `{name}`: " ++ ·)
      let some type := type?
        | throw s!"Vampire did not declare `{name}`, and its type cannot be inferred from step `{step}`"
      if type.hasVar then
        throw s!"Vampire did not declare `{name}`, whose inferred type is polymorphic"
      let id := sig.consts.size
      let decl : ConstDecl := { name, tyParams := 0, type, interp := none }
      sig := { sig with consts := sig.consts.push decl }
      symbols := symbols.insert name (id, [])
      proofSymbols := proofSymbols.push
        { name, const := id, kind? := some kind, introducedBy? := some step
          rule? := some inference.rule }
  -- Formulas.
  let env : Env := { dialect := output.dialect, sig, sorts, symbols }
  let mut steps := #[]
  let mut clausePhase := false
  -- Formulas that Vampire introduces during saturation (induction formulas)
  -- and their preprocessing before their own `cnf_transformation`.
  let mut lateFormulas : Std.HashSet String := {}
  for item in items do
    let .formula name role raw ann := item | continue
    clausePhase := clausePhase || ann.inference?.any (·.rule == "cnf_transformation")
    let late := ann.inference?.any fun inference =>
      inference.rule == "structural_induction_formula" ||
        (inference.rule != "cnf_transformation" && !ann.parents.isEmpty &&
          ann.parents.all lateFormulas.contains)
    if late then lateFormulas := lateFormulas.insert name
    let stepClausePhase := clausePhase && !late
    let raw := normalizeAClause avatar raw
    let stepEnv := { env with clausePhase := stepClausePhase }
    -- A split component over a type variable: `spl <=> ! [X : $tType, …] : C`.
    let polymorphicComponent? := if ann.inference?.any (·.rule == "avatar_definition") then
        match raw with
        | .conn .iff atom@(.sym _) component =>
          if (peelTypeParams component).1.isEmpty then none else some (atom, component)
        | _ => none
      else none
    let (tyParams, binders, formula, componentTyParams, componentBinders, avatarComponent?) ←
      match polymorphicComponent? with
      | some (atom, component) =>
        let (atom, _) ← (resolve atom).run stepEnv |>.mapError (s!"step `{name}`: " ++ ·)
        let (componentTyParams, componentBinders, tm) ← (Decode.formula component).run stepEnv
          |>.mapError (s!"step `{name}`: component: " ++ ·)
        if let .error e := sig.inferTm componentTyParams.size [] tm then
          throw s!"step `{name}`: the split component is ill-typed: {e}"
        pure (#[], #[], atom, componentTyParams, componentBinders, some tm)
      | none =>
        let (tyParams, binders, formula) ← (Decode.formula raw).run stepEnv
          |>.mapError (s!"step `{name}`: " ++ ·)
        let componentBinders ← if ann.inference?.any (·.rule == "avatar_definition") then
            match raw with
            | .conn .iff _ component =>
              (withReader (fun e => { e with tyVars := tyParams }) (leadingBinders component)).run env
                |>.mapError (s!"step `{name}`: " ++ ·)
            | _ => pure #[]
          else pure #[]
        pure (tyParams, binders, formula, #[], componentBinders, none)
    if let .error e := sig.inferTm tyParams.size [] formula then
      throw s!"step `{name}` is ill-typed: {e}"
    let fact? ← match ann.source? with
      | some source => match facts[source]? with
        | some i => pure (some i)
        | none => throw s!"step `{name}` cites unknown input `{source}`"
      | none => pure none
    let nestedCnfBinders := if stepClausePhase then #[] else
      let names := Decode.cnfBinderNames (Decode.peelTypeParams raw).2
      names.extract binders.size names.size
    steps := steps.push { name, role, tyParams, binders, nestedCnfBinders, formula, parents := ann.parents, fact?,
                          inference? := ann.inference?, clausePhase := stepClausePhase
                          existentials := raw.existentials
                          componentBinders, componentTyParams, avatarComponent? }
  return { sig, symbols := proofSymbols, steps := ← parentsFirst (collapseSatTrail steps) }

end VampireHammer.IR.Proof
