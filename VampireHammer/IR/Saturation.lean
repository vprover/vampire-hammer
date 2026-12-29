import VampireHammer.IR.Instances
import VampireHammer.IR.Interpret
import VampireHammer.IR.TPTP
import VampireHammer.SourceNormalization

/-! A model of a focused export can leave a folded application in a
goal-derived clause. Use its printed symbol to revisit occurrences in the
checked problem. No solver term or clause becomes a Lean expression. -/

register_option vampire.irSaturationRefinement : Bool := {
  defValue := true
  descr := "Try checked reductions of symbols remaining in a focused model's saturation set"
}

namespace VampireHammer.IR.Saturation

open Lean Meta

private def flatName (word : String) : Bool :=
  word.startsWith "sF" && word.length > 2 && (word.drop 2).all Char.isDigit

private def words (text : String) : List String :=
  (text.map fun c => if c.isAlphanum || c == '_' || c == '$' then c else ' ').splitOn " "

/-- Vampire can flatten a ground term to a fresh constant. Recognize only
short positive unit equations of the form `c…(…) = sFₙ`. The words are
lookup keys for this rendering, never terms or proof steps. -/
private def naming? (body : String) : Option (String × List String) := do
  let [lhs, rhs] := (body.dropEnd 2).toString.splitOn " = " | none
  guard (flatName rhs && lhs.startsWith "c" && lhs.endsWith ")")
  let mut depth := 0
  let mut key := ""
  let mut keys := []
  let mut closed := false
  for c in lhs.toList do
    if c.isAlphanum || c == '_' then
      guard !closed
      key := key.push c
      continue
    unless closed do
      let suffix := key.drop 1
      let tail := suffix.dropWhile Char.isDigit
      let exported := (key.startsWith "c" || key.startsWith "t") &&
        tail != suffix && tail.startsWith "_"
      guard (exported || (flatName key && c != '('))
      keys := key :: keys
      key := ""
    if c == '(' then
      guard !closed
      depth := depth + 1
    else
      guard (depth > 0 && (c == ')' || c == ','))
      if c == ')' then depth := depth - 1
    closed := c == ')'
  guard (depth == 0)
  return (rhs, keys)

/-- Trace only aliases reached from a goal clause. Equations can occur
in either order, so stop at a fixed point or after one pass per equation. -/
private def resolve (keys : Std.HashSet String) (names : Array (String × List String)) :
    Std.HashSet String := Id.run do
  let mut found := keys
  for _ in [:names.size] do
    let size := found.size
    for (name, args) in names do
      if found.contains name then
        for arg in args do found := found.insert arg
    if found.size == size then break
  return found.filter (·.startsWith "c")

/-- Read short goal clauses only inside a complete SZS saturation block.
Vampire prints the body after the role, usually on the next line. -/
def goalTokens (stdout : String) : Std.HashSet String := Id.run do
  if stdout.utf8ByteSize > 65536 then return {}
  let mut inside := false
  let mut pending : Option Role := none
  let mut tokens : Std.HashSet String := {}
  let mut names := #[]
  for raw in stdout.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line == "% SZS output start Saturation." then
      if inside then return {}
      inside := true
      continue
    unless inside do continue
    if line == "% SZS output end Saturation." then return resolve tokens names
    let mut body := line
    let mut role := Role.negatedConjecture
    if let some previous := pending then
      pending := none
      role := previous
      if line.startsWith "cnf(" || line.startsWith "%" then continue
    else
      unless line.startsWith "cnf(u" do continue
      let rest := line.drop 5
      let suffix := rest.dropWhile Char.isDigit
      if suffix.startsWith ",axiom," then role := .axiom
      let tag := if role == .axiom then ",axiom," else ",negated_conjecture,"
      if suffix == rest || !suffix.startsWith tag then continue
      body := (suffix.drop tag.length).trimAscii.toString
      if body.isEmpty then
        pending := some role
        continue
    unless body.endsWith ")." && body.utf8ByteSize < 384 + 2 && (body.splitOn "|").length ≤ 4 do
      continue
    if role == .axiom then
      if names.size < 32 && body.contains " = sF" then
        if let some pair := naming? body then names := names.push pair
    else
      for word in words body do
        if word.startsWith "c" || flatName word then tokens := tokens.insert word
  return {}

/-- Visit closed propositional applications. For a selected implication
ending in a residual predicate, also inspect its guards. Preprocessing
can eliminate the guard entirely by assigning it false in the model. -/
private partial def occurrences (matchesHead : Nat → List Ty → Bool) (term : Tm)
    (found : Array Tm) (guarded := false) : Array Tm := Id.run do
  if found.size >= 24 then return found
  let (fn, args) := term.getAppFnArgs
  match fn, args with
  | .const id tys, _ =>
    if (guarded || matchesHead id tys) && !found.contains term then return found.push term
  | .builtin .imp _, #[guard, conclusion] =>
    let mut guards := #[guard]
    let mut conclusion := conclusion
    while let (.builtin .imp _, #[next, rest]) := conclusion.getAppFnArgs do
      guards := guards.push next
      conclusion := rest
    let found := occurrences matchesHead conclusion found
    let relevant := match conclusion.getAppFnArgs.1 with
      | .const id tys => matchesHead id tys
      | _ => false
    return guards.foldl (fun acc g => occurrences matchesHead g acc relevant) found
  | .builtin .eq _, #[lhs, rhs] =>
    -- Either side can have been rewritten out of the model. Revisit
    -- both roots if at least one survived. Never descend into binders.
    let relevant := fun (t : Tm) => match t.getAppFnArgs.1 with
      | .const id tys => matchesHead id tys
      | _ => false
    if relevant lhs || relevant rhs then
      return #[lhs, rhs].foldl (fun acc t =>
        if acc.size < 24 && !acc.contains t then acc.push t else acc) found
  | .builtin op _, _ =>
    if op == .not || op == .and || op == .or || op == .iff then
      return args.foldl (fun acc arg => occurrences matchesHead arg acc guarded) found
  | _, _ => pure ()
  return found

/-- Reduce only a closed occurrence from this rendering. A wrapper can
pass through a constructed record or a class projection before exposing a
connective or an application already in the problem.
Preserve both spellings, linked by a checked reflexivity proof. -/
private def reduction? (sig : Signature) (term : Tm) : MetaM (Option (Expr × Expr)) :=
    withoutModifyingState <| withNewMCtxDepth do
  let lhs ← instantiateMVars (← Interpret.interpTm sig.resolver #[] #[] term)
  let some head := lhs.getAppFn.constName? | return none
  if lhs.hasMVar || !lhs.isApp || SourceNormalization.logicalHeads.contains head then return none
  let prop ← isProp lhs
  unless prop do
    let type ← inferType lhs
    if type.isSort || (← isClass? type).isSome || (← isProp type) then return none
  let rhs ← SourceNormalization.normalizeSyntax (← withTransparency .default (whnf lhs))
  if rhs == lhs || rhs.hasMVar || rhs.sizeWithoutSharing > lhs.sizeWithoutSharing + 128 then return none
  if prop && !(rhs.isForall || rhs.getAppFn.isFVar ||
      rhs.getAppFn.constName?.any SourceNormalization.logicalHeads.contains) then return none
  -- For data, only link to an existing symbol or a local value. A
  -- constructor expansion introducing fresh operations is rarely useful.
  unless prop || rhs.getAppFn.isFVar || rhs.isLit || sig.consts.any (fun decl =>
      decl.interp.any fun i => rhs.getAppFn.constName?.any i.value.isAppOf) do return none
  let statement ← if prop then pure (mkIff lhs rhs) else mkEq lhs rhs
  let proof ← if prop then pure (mkApp (mkConst ``Iff.refl) lhs) else mkEqRefl lhs
  check statement
  unless ← isDefEq (← inferType proof) statement do return none
  return some (statement, ← mkExpectedTypeHint proof statement)

/-- Spend only spare slots in the existing targeted pass. The goal and
checked ground facts supply all terms, even for an untrusted executable. -/
def equations (problem : Problem) (output : Output) (stdout : String) (limit : Nat) :
    MetaM (Array Source) := do
  let tokens := goalTokens stdout
  if tokens.isEmpty || limit == 0 then return #[]
  let mut heads : Std.HashSet (Nat × List Ty) := {}
  for (token, id, tys) in output.symbols do
    if tokens.contains token then heads := heads.insert (id, tys)
  if heads.isEmpty then return #[]
  let matchesHead := fun id tys => heads.contains (id, if output.dialect.polymorphic then [] else tys)
  let mut terms := #[]
  for role in #[Role.negatedConjecture, Role.axiom] do
    for (_, index) in output.facts do
      let some fact := problem.facts[index]? | continue
      if fact.role == role && fact.tyParams.isEmpty then
        terms := occurrences matchesHead fact.body terms
  let mut extras : Array Source := #[]
  for term in terms, i in [:terms.size] do
    let some (some (statement, proof)) ← observing? (reduction? problem.sig term) | continue
    if problem.facts.any (·.statement == statement) || extras.any (·.statement == statement) then
      continue
    let name := Name.mkSimple s!"saturation_equation_{i}"
    if problem.facts.any (·.name == name) then continue
    extras := extras.push { name, statement, proof? := some proof }
    if extras.size >= limit then break
  return extras

end VampireHammer.IR.Saturation
