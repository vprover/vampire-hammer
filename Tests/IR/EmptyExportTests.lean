import VampireHammer.IR

open Lean Meta VampireHammer.IR

private inductive NoValues : Type
private abbrev Alias := NoValues

private def checkDomain (domain : Expr) (empty : Bool) : MetaM Unit := do
  let statement ← mkArrow domain (mkConst ``False)
  let t ← translate #[{ name := `premise, statement },
    { name := `goal, role := .negatedConjecture, statement }]
  unless t.problem.facts.size == 2 do throwError "expected two translated facts"
  let (problem, _) ← renderProblem t.problem
  unless problem.facts.map (·.name) == (if empty then #[`goal] else #[`premise, `goal]) do
    throwError "unexpected export for {domain}"

run_meta do
  checkDomain (mkConst ``PEmpty [.succ .zero]) true
  checkDomain (mkConst ``Alias) true
  checkDomain (mkConst ``Nat) false
  withLocalDeclD `α (mkSort .one) fun α => do
    checkDomain α false
    withLocalDeclD `h (← mkArrow α (mkConst ``False)) fun _ => do
      checkDomain α true
      withOptions (·.setBool `vampire.onlyFacts true) <| checkDomain α false
      withLocalDeclD `x α fun _ => checkDomain α false
    withLocalDeclD `h (mkNot (← mkAppM ``Nonempty #[α])) fun _ =>
      checkDomain α true

-- The temporary Inhabited instance introduced by assume should vanish
-- when the proof ignores it, even for an abstract domain.
run_meta do
  withLocalDeclD `α (mkSort .one) fun α => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
    let (inner, assumed) ← VampireHammer.EmptyDomains.assume goal.mvarId! α
    inner.assign (mkConst ``True.intro)
    let remaining ← VampireHammer.EmptyDomains.discharge goal.mvarId! α assumed
    unless remaining.isNone && (← instantiateMVars goal).isConstOf ``True.intro do
      throwError "unused instance was retained"

private inductive AtZero : Nat → Type where
  | zero : AtZero 0

private def checkSources (α : Expr) (empty : Bool) (heartbeats := 1200) : MetaM Unit := do
  withLocalDeclD `P (← mkArrow α (mkSort .zero)) fun p => do
    let all ← withLocalDeclD `x α fun x => mkForallFVars #[x] (mkApp p x)
    let ex := mkNot (mkApp2 (mkConst ``Exists [.one]) α p)
    withLocalDeclD `h ex fun h => withLocalDeclD `neg (mkNot all) fun neg => do
      let sources : Array Source := #[
        { name := `h, statement := ex, proof? := some h },
        { name := `neg, statement := mkNot all, proof? := some neg, role := .negatedConjecture }]
      let result ← simplifyEmptySources sources #[] heartbeats
      unless result.size == 2 do throwError "dropped hypothesis or negated goal"
      for s in result do
        let some proof := s.proof? | throwError "lost proof"
        check proof
        unless ← isDefEq (← inferType proof) s.statement do throwError "incorrect rewrite proof"
        if empty then
          let expected := if s.name == `h then mkNot (mkConst ``False) else mkNot (mkConst ``True)
          unless s.statement == expected do
            throwError "domain {α} was not simplified in {s.statement}"
        else unless s.statement == ex || s.statement == mkNot all do
          throwError "unexpected change for {α}"

run_meta do
  checkSources (mkConst ``NoValues) true
  checkSources (mkConst ``NoValues) false 0
  checkSources (mkApp (mkConst ``AtZero) (mkNatLit 1)) true
  checkSources (mkApp (mkConst ``AtZero) (mkNatLit 0)) false
  withLocalDeclD `α (mkSort .one) fun α => do
    checkSources α false
    withLocalDeclD `empty (← mkArrow α (mkConst ``False)) fun _ => do
      checkSources α true
      withOptions (·.setBool `vampire.onlyFacts true) <| checkSources α false

-- Even in an inconsistent context a witness takes precedence over the
-- emptiness search.
run_meta do
  withLocalDeclD `α (mkSort .one) fun α => do
    let statement ← mkArrow α (mkConst ``False)
    withLocalDeclD `h statement fun h => do
      let sources : Array Source := #[{ name := `h, statement, proof? := some h }]
      unless (← simplifyEmptySources sources).isEmpty do throwError "kept vacuous premise"
      withLocalDeclD `x α fun _ => do
        unless (← simplifyEmptySources sources).size == 1 do throwError "ignored local witness"

private def checkRetry (type : Expr) (retry : Bool) : MetaM Unit := do
  let sig : Signature := { tycons := #[{ name := "t", arity := 0, interp := { value := type } }] }
  let output : Output := { dialect := .tf0, text := "", sorts := #[("t", 0, [])], symbols := #[], facts := #[] }
  let candidates ← Replay.assumptionCandidates { sig } output
  unless candidates.size == (if retry then 1 else 0) do throwError "wrong retry policy for {type}"

run_meta do
  checkRetry (mkConst ``NoValues) false
  checkRetry (mkApp (mkConst ``AtZero) (mkNatLit 1)) false
  withLocalDeclD `α (mkSort .one) fun α => checkRetry α true
