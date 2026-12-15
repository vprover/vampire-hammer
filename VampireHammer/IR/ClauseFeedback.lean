import VampireHammer.IR.TPTP
import VampireHammer.Export.SuggestedLemmas
import VampireHammer.FactReporting

/-!
Select additional checked Lean theorems using the symbols that survived an
unsuccessful Vampire search. A clause is a retrieval query. The only facts
returned here are theorem applications from the current Lean environment.
-/

namespace VampireHammer.IR.ClauseFeedback

open Lean Meta

structure Clue where
  score : Nat
  text : String
  deriving BEq, Repr, Inhabited

private def appendClue (clues : Array Clue) (record : String.Slice) : Array Clue := Id.run do
  if clues.size == 8 then return clues
  let digits := (record.takeWhile Char.isDigit).toString
  unless digits.length ≤ 3 && (record.drop digits.length).startsWith " " do return clues
  let some score := digits.toNat? | return clues
  let text := (record.drop (digits.length + 1)).toString
  if score == 0 || score > 300 || text.isEmpty || text.utf8ByteSize ≥ 384 then return clues
  if clues.any (·.text == text) then return clues
  return clues.push { score, text }

/-- The original bounded comment block. A missing header and an empty sample
are distinct, so a custom binary without the hooks can be diagnosed. -/
def parse? (stdout : String) : Option (Array Clue) := do
  let mut started := false
  let mut result := #[]
  for line in stdout.splitOn "\n" do
    if !started then
      started := line == "% VH_FEEDBACK 1"
      continue
    unless line.startsWith "% VH_CLAUSE " do break
    result := appendClue result (line.drop "% VH_CLAUSE ".length)
    if result.size == 8 then break
  guard started
  return result

structure RankedClues where
  productive : Array Clue := #[]
  unresolved : Array Clue := #[]
  deriving BEq, Repr, Inhabited

/-- Version two keeps the two samples separate until we know the verdict
for the whole probe, which may have run multiple portfolio workers. -/
def parseRanked? (stdout : String) : Option RankedClues := do
  let mut started := false
  let mut result : RankedClues := {}
  for line in stdout.splitOn "\n" do
    if !started then
      started := line == "% VH_FEEDBACK 2"
      continue
    if line.startsWith "% VH_PRODUCTIVE " then
      let productive := appendClue result.productive (line.drop "% VH_PRODUCTIVE ".length)
      result := { result with productive }
    else if line.startsWith "% VH_UNRESOLVED " then
      let unresolved := appendClue result.unresolved (line.drop "% VH_UNRESOLVED ".length)
      result := { result with unresolved }
    else break
    if result.productive.size == 8 && result.unresolved.size == 8 then break
  guard started
  return result

/-- Follow the exact symbol mapping for this rendering. Generated skolems,
sort names, local variables and unknown tokens have no theorem index. -/
private def indexedSymbols (problem : Problem) (output : Output) :
    Std.HashMap String Name := Id.run do
  let mut names : Std.HashMap String Name := {}
  for (token, id, _) in output.symbols do
    let some decl := problem.sig.consts[id]? | continue
    let some interp := decl.interp | continue
    let some head := interp.value.consumeMData.getAppFn.constName? | continue
    names := names.insert token head
  return names

/-- Permit the native sampler to discard clauses without any searchable
constant. For very large exports fall back to filtering on the Lean side. -/
def symbolFilter? (problem : Problem) (output : Output) : Option String := do
  let keys := String.intercalate " " (indexedSymbols problem output).keys
  guard (!keys.isEmpty && keys.utf8ByteSize ≤ 32768)
  return keys

private def collectSymbols (names : Std.HashMap String Name) (clues : Array Clue) :
    Std.HashMap Name Nat := Id.run do
  let mut weights : Std.HashMap Name Nat := {}
  for clue in clues do
    let words := clue.text.map fun c =>
      if c.isAlphanum || c == '_' || c == '$' then c else ' '
    for word in words.splitOn " " do
      let some name := names[word]? | continue
      weights := weights.insert name (max clue.score (weights.getD name 0))
  return weights

def symbols (problem : Problem) (output : Output) (clues : Array Clue) : Std.HashMap Name Nat :=
  collectSymbols (indexedSymbols problem output) clues

/-- Normalize each ranking independently. A model signals missing premises,
so give the unresolved frontier three times the influence of productive
clauses. On timeout or give-up, give both rankings equal influence. -/
def blend (model : Bool) (productive unresolved : Std.HashMap Name Nat) :
    Std.HashMap Name Nat := Id.run do
  let mut weights : Std.HashMap Name Nat := {}
  for (ranking, share) in #[(productive, 1), (unresolved, if model then 3 else 1)] do
    let peak := ranking.fold (fun best _ score => max best score) 1
    for (name, score) in ranking do
      weights := weights.insert name (weights.getD name 0 + share * 300 * score / peak)
  return weights

structure Evidence where
  protocol : Nat := 0
  clues : Nat := 0
  productive : Nat := 0
  unresolved : Nat := 0
  weights : Std.HashMap Name Nat := {}
  deriving Inhabited

def evidence (problem : Problem) (output : Output) (stdout : String)
    (terminationAware model : Bool) : Evidence := Id.run do
  if terminationAware then
    let some clues := parseRanked? stdout | return {}
    let names := indexedSymbols problem output
    let weights := blend model (collectSymbols names clues.productive)
      (collectSymbols names clues.unresolved)
    return {
      protocol := 2
      clues := clues.productive.size + clues.unresolved.size
      productive := clues.productive.size
      unresolved := clues.unresolved.size
      weights }
  let some clues := parse? stdout | return {}
  return { protocol := 1, clues := clues.size, weights := symbols problem output clues }

private def higher (x y : Name × Nat) : Bool :=
  x.2 > y.2 || (x.2 == y.2 && Name.lt x.1 y.1)

/-- Prefer theorems covering several strong clues, especially bridges back
to the existing problem. Discount declarations introducing many new symbols. -/
def relevance (weights : Std.HashMap Name Nat) (known : Std.HashSet Name)
    (type : Expr) : Nat := Id.run do
  let mut evidence := 0
  let mut shared := 0
  let mut fresh := 0
  for name in type.getUsedConstants do
    if let some score := weights[name]? then evidence := evidence + score
    else if known.contains name then shared := shared + 1
    else fresh := fresh + 1
  if evidence == 0 then return 0
  -- A shorter statement with the same evidence usually needs fewer
  -- instantiations. Unknown symbols cost more than familiar ones.
  return evidence * 1000 / (16 + 4 * fresh + shared + type.approxDepth.toNat)

private abbrev Namespaces := Std.HashMap Name (List ConstantInfo)

-- Group imported theorem declarations without walking their types. The
-- cache belongs to this import environment, including its async branches.
private initialize namespaceCache : EnvExtension (Option (Std.Mutex (Option Namespaces))) ←
  registerEnvExtension (some <$> Std.Mutex.new none) (asyncMode := .local)

private def importedNamespaces (env : Environment) : MetaM Namespaces := do
  let some cache := namespaceCache.getState env | return {}
  cache.atomically do
    if let some groups ← get then return groups
    let mut groups : Namespaces := {}
    for data in env.header.moduleData do
      Core.checkSystem "clause feedback namespace index"
      for info in data.constants do
        unless info.isTheorem && !info.name.isInternal && !isPrivateName info.name do continue
        groups := groups.alter info.name.getPrefix fun old => some (info :: old.getD [])
    set (some groups)
    return groups

private def candidates (env : Environment) (weights : Std.HashMap Name Nat) :
    MetaM (Std.HashSet Name) := do
  let mut names : Std.HashSet Name := {}
  -- Search the defining modules and namespaces of the strongest symbols.
  -- Always require an exact occurrence in the type, even inside a namespace.
  let mentions (type : Expr) := (type.find? fun e => e.constName?.any weights.contains).isSome
  let mut modules : Std.HashSet Nat := {}
  let mut scopes : Std.HashSet Name := {}
  for (name, _) in (weights.toArray.qsort higher).take 12 do
    let some mod := env.getModuleIdxFor? name | continue
    modules := modules.insert mod.toNat
    scopes := (scopes.insert name.getPrefix).insert name
  for mod in modules do
    for info in env.header.moduleData[mod]!.constants do
      if info.isTheorem && !info.name.isInternal && !isPrivateName info.name && mentions info.type then
        names := names.insert info.name
  if !scopes.isEmpty then
    let groups ← importedNamespaces env
    for scope in scopes do
      for info in groups.getD scope [] do
        checkSystem "clause feedback statement lookup"
        if mentions info.type then names := names.insert info.name
  for info in ← env.getLocalConstantInfos (skipTheoremSubDecls := true) do
    if info.kind != .thm || (privateToUserName info.name).isInternal then continue
    if mentions info.toConstantVal.type then names := names.insert info.name
  return names

/-- Selection runs inside the caller's optional export checkpoint. -/
def select (problem : Problem) (weights : Std.HashMap Name Nat)
    (exclude? : Option Name) (limit : Nat) : MetaM (Array Lemma) := do
  if limit == 0 || weights.isEmpty then return #[]
  trace[vampire.premises] "Clause feedback symbols {weights.toArray.qsort higher}"
  let env ← getEnv
  let available := SuggestedLemmas.availableBefore env exclude?
  let mut existing : Std.HashSet Name := {}
  let mut statements : Std.HashSet Expr := {}
  let mut known : Std.HashSet Name := {}
  for fact in problem.facts do
    statements := statements.insert fact.statement
    for name in fact.statement.getUsedConstants do known := known.insert name
    if let some proof := fact.proof? then
      for name in proof.getUsedConstants do existing := existing.insert name
  let mut ranked := #[]
  for name in ← candidates env weights do
    checkSystem "clause feedback ranking"
    if exclude? == some name || existing.contains name || (privateToUserName name).isInternal ||
        Linter.isDeprecated env name || completionBlackListExt.isTagged env name then continue
    let some (.thmInfo info) := env.find? name | continue
    let score := relevance weights known info.type
    if score > 0 then ranked := ranked.push (name, score)
  let mut result := #[]
  for (name, score) in ranked.qsort higher do
    if result.size >= min limit 32 then break
    checkSystem "clause feedback selection"
    unless available name do continue
    -- In an editor the previous proof in this file may still be a hole.
    if (env.getModuleIdxFor? name).isNone then
      let some (.thmInfo info) := env.find? name | continue
      if info.value.hasSorry then continue
    let some lemma ← AttributeLemmas.polymorphicLemma? name | continue
    if statements.contains lemma.type then continue
    statements := statements.insert lemma.type
    trace[vampire.premises] "Selected clause feedback lemma {name} (score {score})"
    let lemma := { lemma with deriv := .leaf s!"clause feedback lemma {name}" }
    result := result.push (FactReporting.markLemma lemma)
  return result

end VampireHammer.IR.ClauseFeedback
