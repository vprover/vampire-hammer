import VampireHammer.IR.Basic
import Std.Data.HashMap

/-!
# TPTP rendering of IR problems

Four dialects are supported:

| Dialect | Polymorphic | Higher-order | TPTP |
| --- | --- | --- | --- |
| `tf0` | no | no | `tff`, TF0 |
| `tf1` | yes | no | `tff`, TF1 (`!>` type schemas, explicit type arguments) |
| `th0` | no | yes | `thf`, TH0 |
| `th1` | yes | yes | `thf`, TH1 (`!>` type schemas, `@` type application) |

Monomorphic dialects give every ground instance of a type constructor or
polymorphic constant its own TPTP name. `Output.sorts` and `Output.symbols`
record what each emitted name denotes, so that prover output can be decoded
back into the IR.

The first-order dialects use FOOL for propositions as data: `$o` arguments,
`$o`-typed variables and quantifiers, and `$ite`. They reject function types
and lambda abstraction outside quantifiers. Vampire's THF has no `$ite`, so
the higher-order dialects reject the built-in conditional; the frontend then
axiomatizes it (`IR/IteAxioms.lean`).

The first-order dialects declare the problem's datatypes with Vampire's
`datatype` units (`tff(n, datatype, list: [nil, cons]).`), after the type
declarations of the sort and its constructors. A monomorphic dialect declares
every rendered ground instance. Laws (`Role.law`) are not rendered: replay binds
them as local hypotheses.
-/

namespace VampireHammer.IR

inductive Dialect where
  | tf0 | tf1 | th0 | th1
  deriving Inhabited, BEq, Repr, DecidableEq

namespace Dialect

def polymorphic : Dialect → Bool
  | .tf1 | .th1 => true
  | _ => false

def higherOrder : Dialect → Bool
  | .th0 | .th1 => true
  | _ => false

def keyword (d : Dialect) : String := if d.higherOrder then "thf" else "tff"

instance : ToString Dialect where
  toString
    | .tf0 => "tf0"
    | .tf1 => "tf1"
    | .th0 => "th0"
    | .th1 => "th1"

end Dialect

/-- A rendered problem with the reverse mapping of emitted names. -/
structure Output where
  dialect : Dialect
  text : String
  /-- Emitted sort or type constructor names: the type constructor and, in
  monomorphic dialects, the ground arguments of the instance. -/
  sorts : Array (String × Nat × List Ty)
  /-- Emitted symbol names: the constant and, in monomorphic dialects, the
  ground type arguments of the instance. -/
  symbols : Array (String × Nat × List Ty)
  /-- Emitted formula names paired with the index of their fact. -/
  facts : Array (String × Nat)
  /-- Emitted `datatype` units: the sort (or ground instance) each declares. -/
  datatypes : Array (Nat × List Ty) := #[]
  deriving Inhabited

namespace TPTP

private structure State where
  sortNames : Std.HashMap (Nat × List Ty) String := {}
  symbolNames : Std.HashMap (Nat × List Ty) String := {}
  sorts : Array (String × Nat × List Ty) := #[]
  symbols : Array (String × Nat × List Ty) := #[]
  /-- Per-declaration instance counters for monomorphic names. -/
  instances : Std.HashMap (Bool × Nat) Nat := {}
  sortLines : Array String := #[]
  symbolLines : Array String := #[]

private structure Context where
  dialect : Dialect
  sig : Signature

private abbrev PrintM := ReaderT Context (StateT State (Except String))

private def fail (message : String) : PrintM α := throw s!"TPTP export: {message}"

/-- Turn a Lean name into the tail of a TPTP `lower_word`. -/
def sanitize (hint : String) : String :=
  let last := (hint.splitOn ".").getLast?.getD hint
  let chars := last.toList.map fun c => if c.isAlphanum && c.toNat < 128 then c else '_'
  String.ofList (chars.take 24)

private def tyVarName (i : Nat) : String := s!"T{i}"
private def varName (level : Nat) : String := s!"X{level}"

private def instanceName (isConst : Bool) (id : Nat) (hint : String) (args : List Ty) :
    PrintM String := do
  let base := s!"{if isConst then "c" else "t"}{id}_{sanitize hint}"
  if args.isEmpty || (← read).dialect.polymorphic then return base
  let n := (← get).instances.getD (isConst, id) 0
  modify fun s => { s with instances := s.instances.insert (isConst, id) (n + 1) }
  return s!"{base}_{n}"

mutual

/-- Render a type. In monomorphic dialects this declares ground sorts on
demand. -/
private partial def renderTy (ty : Ty) : PrintM String := do
  let ctx ← read
  match ty with
  | .var i =>
    unless ctx.dialect.polymorphic do fail "type variable in a monomorphic dialect"
    return tyVarName i
  | .prop => return "$o"
  | .arrow d c =>
    unless ctx.dialect.higherOrder do fail "function type in a first-order dialect"
    return s!"({← renderTy d} > {← renderTy c})"
  | .con c args =>
    let name ← sortName c args
    if args.isEmpty || !ctx.dialect.polymorphic then return name
    let args ← args.mapM renderTy
    if ctx.dialect.higherOrder then
      return s!"({String.intercalate " @ " (name :: args)})"
    else
      return s!"{name}({String.intercalate ", " args})"

/-- The TPTP name of a type constructor (polymorphic dialects) or of a ground
instance of one (monomorphic dialects), declaring it on first use. -/
private partial def sortName (c : Nat) (args : List Ty) : PrintM String := do
  let ctx ← read
  let key := if ctx.dialect.polymorphic then (c, []) else (c, args)
  -- TF1 type arguments must be sorts at every occurrence. Monomorphic
  -- dialects name each ground instance, so any argument types are fine there.
  if ctx.dialect.polymorphic && !ctx.dialect.higherOrder && !args.all Ty.isFirstOrderSort then
    fail s!"type constructor {c} is applied to a non-sort type in a first-order dialect"
  if let some name := (← get).sortNames[key]? then return name
  let some decl := ctx.sig.tycons[c]? | fail s!"unknown type constructor {c}"
  if !ctx.dialect.polymorphic && args.any Ty.hasVar then
    fail s!"non-ground instance of {decl.name} in a monomorphic dialect"
  let name ← instanceName false c decl.name key.2
  let arity := if ctx.dialect.polymorphic then decl.arity else 0
  let kind := if arity == 0 then "$tType"
    else if ctx.dialect.higherOrder then
      String.intercalate " > " (List.replicate (arity + 1) "$tType")
    else if arity == 1 then "$tType > $tType"
    else s!"({String.intercalate " * " (List.replicate arity "$tType")}) > $tType"
  modify fun s => { s with
    sortNames := s.sortNames.insert key name
    sorts := s.sorts.push (name, key)
    sortLines := s.sortLines.push s!"{ctx.dialect.keyword}(type_{name}, type, {name}: {kind})." }
  return name

end

/-- Whether a type is an individual sort in the current first-order dialect.
A monomorphic dialect names each ground instance of a type constructor, so
`Arrow(α, $o)` is a sort there; TF1 type arguments must be sorts themselves. -/
private def isSort (ty : Ty) : PrintM Bool := do
  if (← read).dialect.polymorphic then return ty.isFirstOrderSort
  return match ty with
    | .con .. | .var _ => true
    | _ => false

/-- `!>[T0: $tType, …]: ` for a type schema with `n` parameters. -/
private def schemaPrefix (n : Nat) : String :=
  if n == 0 then ""
  else s!"!>[{String.intercalate ", " ((List.range n).map fun i => s!"{tyVarName i}: $tType")}]: "

/-- Render the declared type of a constant (or constant instance). -/
private def renderDeclType (tyParams : Nat) (type : Ty) : PrintM String := do
  let ctx ← read
  if ctx.dialect.higherOrder then
    return schemaPrefix tyParams ++ (← renderTy type)
  let (domains, result) := type.unArrows
  for d in domains do
    unless d == .prop || (← isSort d) do
      fail s!"argument type {repr d} is not a first-order sort or $o"
  unless result == .prop || (← isSort result) do
    fail s!"result type {repr result} is not a first-order sort"
  let result ← renderTy result
  let domains ← domains.mapM renderTy
  let body := match domains with
    | [] => result
    | [d] => s!"({d} > {result})"
    | _ => s!"(({String.intercalate " * " domains}) > {result})"
  return schemaPrefix tyParams ++ body

/-- The TPTP name of a constant (polymorphic dialects) or a ground instance
(monomorphic dialects), declaring it on first use. -/
private def symbolName (c : Nat) (tys : List Ty) : PrintM String := do
  let ctx ← read
  let key := if ctx.dialect.polymorphic then (c, []) else (c, tys)
  if let some name := (← get).symbolNames[key]? then return name
  let some decl := ctx.sig.consts[c]? | fail s!"unknown constant {c}"
  if !ctx.dialect.polymorphic && tys.any Ty.hasVar then
    fail s!"non-ground instance of {decl.name} in a monomorphic dialect"
  let name ← instanceName true c decl.name key.2
  let (tyParams, type) := if ctx.dialect.polymorphic then (decl.tyParams, decl.type)
    else (0, decl.type.subst tys.toArray)
  let typeText ← try renderDeclType tyParams type
    catch e => fail s!"cannot declare {decl.name}: {e}"
  modify fun s => { s with
    symbolNames := s.symbolNames.insert key name
    symbols := s.symbols.push (name, key)
    symbolLines := s.symbolLines.push s!"{ctx.dialect.keyword}(type_{name}, type, {name}: {typeText})." }
  return name

/-- A constant head with its explicit type arguments: the name and, in
polymorphic dialects, the rendered type arguments. -/
private def constHead (c : Nat) (tys : List Ty) : PrintM (String × List String) := do
  let name ← symbolName c tys
  if (← read).dialect.polymorphic then return (name, ← tys.mapM renderTy)
  return (name, [])

private def constType (c : Nat) (tys : List Ty) : PrintM Ty := do
  let some decl := (← read).sig.consts[c]? | fail s!"unknown constant {c}"
  return decl.type.subst tys.toArray

/-! ## First-order dialects -/

mutual

private partial def foFormula (t : Tm) (depth : Nat) : PrintM String := do
  let (head, args) := t.getAppFnArgs
  match head, args.toList with
  | .builtin .true _, [] => return "$true"
  | .builtin .false _, [] => return "$false"
  | .builtin .not _, [p] => return s!"(~ {← foFormula p depth})"
  | .builtin .and _, [p, q] => binary "&" p q
  | .builtin .or _, [p, q] => binary "|" p q
  | .builtin .imp _, [p, q] => binary "=>" p q
  | .builtin .iff _, [p, q] => binary "<=>" p q
  | .builtin .eq [ty], [a, b] =>
    if ty == .prop then binary "<=>" a b
    else
      unless ← isSort ty do fail s!"equality at the non-sort type {repr ty}"
      return s!"({← foTerm a depth} = {← foTerm b depth})"
  | .builtin .all [ty], [.lam _ body] => quantifier "!" ty body
  | .builtin .ex [ty], [.lam _ body] => quantifier "?" ty body
  | .builtin .ite [.prop], [c, a, b] =>
    return s!"$ite({← foFormula c depth}, {← foFormula a depth}, {← foFormula b depth})"
  | .const c tys, _ =>
    let (_, result) := (← constType c tys).unArrows
    unless result == .prop do fail "non-propositional term in formula position"
    application c tys args depth
  -- FOOL: a `$o` variable is a formula.
  | .bvar i, [] =>
    if i ≥ depth then fail s!"loose bound variable {i}"
    return varName (depth - 1 - i)
  | .bvar _, _ => fail "applied variable in a first-order dialect"
  | _, _ => fail s!"unsupported formula {repr t}"
where
  binary (op : String) (p q : Tm) : PrintM String :=
    return s!"({← foFormula p depth} {op} {← foFormula q depth})"
  quantifier (q : String) (ty : Ty) (body : Tm) : PrintM String := do
    unless ty == .prop || (← isSort ty) do
      fail s!"quantification over the non-sort type {repr ty}"
    return s!"({q} [{varName depth}: {← renderTy ty}] : {← foFormula body (depth + 1)})"

private partial def foTerm (t : Tm) (depth : Nat) : PrintM String := do
  let (head, args) := t.getAppFnArgs
  match head, args.toList with
  | .bvar i, [] =>
    if i ≥ depth then fail s!"loose bound variable {i}"
    return varName (depth - 1 - i)
  | .builtin .ite [ty], [c, a, b] =>
    unless ← isSort ty do fail s!"conditional at the non-sort type {repr ty}"
    return s!"$ite({← foFormula c depth}, {← foTerm a depth}, {← foTerm b depth})"
  | .const c tys, _ =>
    let (_, result) := (← constType c tys).unArrows
    unless ← isSort result do fail "non-sort term in argument position"
    application c tys args depth
  | _, _ => fail s!"unsupported first-order term {repr t}"

private partial def application (c : Nat) (tys : List Ty) (args : Array Tm) (depth : Nat) :
    PrintM String := do
  let (domains, _) := (← constType c tys).unArrows
  unless domains.length == args.size do
    fail s!"partial application of constant {c} ({args.size} of {domains.length} arguments)"
  let (name, tyArgs) ← constHead c tys
  for ty in tys do
    if (← read).dialect.polymorphic && !ty.isFirstOrderSort then
      fail s!"type argument {repr ty} is not a first-order sort"
  -- FOOL: an argument of type `$o` is a formula.
  let args ← (domains.zip args.toList).mapM fun (domain, arg) =>
    if domain == .prop then foFormula arg depth else foTerm arg depth
  let all := tyArgs ++ args
  return if all.isEmpty then name else s!"{name}({String.intercalate ", " all})"

end

/-! ## Higher-order dialects -/

private partial def hoTerm (t : Tm) (depth : Nat) : PrintM String := do
  let (head, args) := t.getAppFnArgs
  match head, args.toList with
  | .builtin .true _, [] => return "$true"
  | .builtin .false _, [] => return "$false"
  | .builtin .not _, [p] => return s!"(~ {← hoTerm p depth})"
  | .builtin .and _, [p, q] => binary "&" p q
  | .builtin .or _, [p, q] => binary "|" p q
  | .builtin .imp _, [p, q] => binary "=>" p q
  | .builtin .iff _, [p, q] => binary "<=>" p q
  | .builtin .eq _, [a, b] => binary "=" a b
  | .builtin .all [ty], [.lam _ body] => binder "!" ty body
  | .builtin .ex [ty], [.lam _ body] => binder "?" ty body
  | .builtin .ite _, _ => fail "THF export has no conditional yet"
  | .builtin b _, _ => fail s!"built-in {repr b} is not in normal form"
  | .lam ty body, [] => binder "^" ty body
  | _, _ =>
    let headText ← match head with
      | .bvar i =>
        if i ≥ depth then fail s!"loose bound variable {i}"
        pure (varName (depth - 1 - i))
      | .const c tys => do
        let (name, tyArgs) ← constHead c tys
        pure (if tyArgs.isEmpty then name else s!"({String.intercalate " @ " (name :: tyArgs)})")
      | .lam .. => hoTerm head depth
      | _ => fail s!"unsupported head {repr head}"
    if args.isEmpty then return headText
    let args ← args.toList.mapM (hoTerm · depth)
    return s!"({String.intercalate " @ " (headText :: args)})"
where
  binary (op : String) (p q : Tm) : PrintM String :=
    return s!"({← hoTerm p depth} {op} {← hoTerm q depth})"
  binder (q : String) (ty : Ty) (body : Tm) : PrintM String :=
    return s!"({q} [{varName depth}: {← renderTy ty}] : {← hoTerm body (depth + 1)})"

private def roleText : Role → String
  | .axiom | .law | .bridge => "axiom"
  | .negatedConjecture => "negated_conjecture"

private def renderFact (fact : Fact) : PrintM String := do
  let ctx ← read
  if fact.tyParams.size > 0 && !ctx.dialect.polymorphic then
    fail s!"fact {fact.name} has type parameters in a monomorphic dialect"
  let body := fact.body.etaBuiltins
  let formula ← if ctx.dialect.higherOrder then hoTerm body 0 else foFormula body 0
  if fact.tyParams.isEmpty then return formula
  let params := (List.range fact.tyParams.size).map fun i => s!"{tyVarName i}: $tType"
  return s!"(! [{String.intercalate ", " params}] : {formula})"

/-- The `datatype` unit of one sort or ground instance `key`, declaring its
constructors' instances on demand. A datatype whose constructors have no
first-order declaration is left out, with the state as before. -/
private def renderDatatype (dt : Datatype) (key : Nat × List Ty) : PrintM (Option String) := do
  try
    let name ← sortName key.1 key.2
    let ctors ← dt.ctors.mapM (symbolName · key.2)
    return some s!"tff(datatype_{name}, datatype, {name}: [{String.intercalate ", " ctors.toList}])."
  catch _ => return none

/-- The `datatype` units of the rendered datatype sorts. In monomorphic dialects
a constructor's declaration may render a new ground instance (`list(list(nat))`
for `cons`), so the rendered sorts are revisited until no instance is left. -/
private def renderDatatypes (datatypes : Array Datatype) : PrintM (Array ((Nat × List Ty) × String)) := do
  let ctx ← read
  if ctx.dialect.higherOrder || datatypes.isEmpty then return #[]
  let mut visited : Array (Nat × List Ty) := #[]
  let mut units := #[]
  repeat
    let pending := (← get).sorts.filterMap fun (_, c, args) =>
      if visited.contains (c, args) then none
      else (datatypes.find? (·.tycon == c)).map ((c, args), ·)
    if pending.isEmpty then break
    for (key, dt) in pending do
      visited := visited.push key
      if let some line ← renderDatatype dt key then units := units.push (key, line)
  return units

end TPTP

open TPTP in
/-- Render a problem in the given dialect. -/
def Problem.toTPTP (p : Problem) (dialect : Dialect) : Except String Output := do
  let action : PrintM (Array String × Array (String × Nat) × Array (Nat × List Ty)) := do
    let mut lines := #[]
    let mut names := #[]
    for (fact, i) in p.facts.zipIdx do
      if fact.role == .law then continue
      if fact.role == .bridge && (dialect.higherOrder || p.datatypes.isEmpty) then continue
      let name := s!"f{i}_{sanitize fact.name.toString}"
      let formula ← try renderFact fact catch e => fail s!"fact {fact.name}: {e}"
      lines := lines.push s!"{dialect.keyword}({name}, {roleText fact.role}, {formula})."
      names := names.push (name, i)
    let units ← renderDatatypes p.datatypes
    return (lines ++ units.map (·.2), names, units.map (·.1))
  let ((lines, facts, datatypes), st) ← (action.run { dialect, sig := p.sig }).run {}
  let text := String.intercalate "\n" (st.sortLines ++ st.symbolLines ++ lines).toList ++ "\n"
  return { dialect, text, sorts := st.sorts, symbols := st.symbols, facts, datatypes }

/-- The dialects able to express a problem, from most to least restrictive:
monomorphic before polymorphic, first-order before higher-order. -/
def Problem.candidateDialects (p : Problem) : List Dialect :=
  if p.facts.any (fun f => f.role != .law && f.tyParams.size > 0) then [.tf1, .th1]
  else [.tf0, .tf1, .th0, .th1]

/-- Render a problem in the most restrictive dialect that can express it. -/
def Problem.toTPTPAuto (p : Problem) : Except String Output := do
  let mut errors := #[]
  for dialect in p.candidateDialects do
    match p.toTPTP dialect with
    | .ok output => return output
    | .error e => errors := errors.push s!"{dialect}: {e}"
  throw (String.intercalate "\n" errors.toList)

end VampireHammer.IR
