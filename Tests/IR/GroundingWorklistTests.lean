import VampireHammer.IR.Instances

open Lean Meta VampireHammer.IR

namespace GroundingWorklistTests

axiom a : (n : Nat) → Fin n → Prop
axiom b : (n : Nat) → Fin n → Prop
axiom c : (n : Nat) → Fin n → Prop
axiom g : Prop
axiom x : Fin 1
axiom start : a 1 x
axiom ab (n : Nat) (y : Fin n) : a n y → b n y
axiom bc (n : Nat) (y : Fin n) : b n y → c n y
axiom cg (n : Nat) (y : Fin n) : c n y → g

axiom z : Fin 2
axiom kickoff : (n : Nat) → Fin n → Prop
axiom start₂ : kickoff 2 z
axiom bridge (n : Nat) (y : Fin n) : kickoff n y → a n y

private def source (name : Name) : MetaM Source := do
  return {name, statement := (← getConstInfo name).type, proof? := some (mkConst name)}

private def checkGrounded (facts : Array Source) : MetaM Unit := do
  for fact in facts do
    let some proof := fact.proof? | throwError "expected proof for {fact.name}"
    unless ← isDefEq (← inferType proof) fact.statement do
      throwError "invalid proof for {fact.name}"

run_meta do
  let orders := #[#[``cg, ``bc, ``ab], #[``cg, ``ab, ``bc], #[``bc, ``cg, ``ab],
    #[``bc, ``ab, ``cg], #[``ab, ``cg, ``bc], #[``ab, ``bc, ``cg]]
  for (order, legacyGrounds) in orders.zip #[false, true, false, false, true, true] do
    let sources ← (order.push ``start).mapM source
    for (mode, expected) in #[("worklist", true), ("current", legacyGrounds), ("extra", true)] do
      let facts ← Instances.groundUnrepresentable sources [] (mode := mode)
      checkGrounded facts
      if facts.any (·.name == ``cg) == expected then
        throwError "grounding mode {mode} did not produce the expected result for {order}"
  let sources ← (orders[0]!.push ``start).mapM source
  let facts ← withOptions (vampire.irGroundingRetryLimit.set · 0) <|
    Instances.groundUnrepresentable sources []
  unless facts.any (·.name == ``cg) do
    throwError "grounding ignored the retry limit"

-- The first sweep grounds `ab` using `x`. A later rule publishes the
-- application that permits a second instance using `z`.
run_meta do
  let sources ← #[``ab, ``bridge, ``start, ``start₂].mapM source
  let facts ← Instances.groundUnrepresentable sources []
  checkGrounded facts
  for y in [``x, ``z] do
    let expected ← inferType (mkApp2 (mkConst ``ab)
      (mkNatLit (if y == ``x then 1 else 2)) (mkConst y))
    let matching ← facts.filterM fun fact => isDefEq fact.statement expected
    unless matching.size == 1 do
      throwError "expected exactly one specialization of ab at {y}"

opaque family : Unit → Type := fun _ => Nat
axiom sectionValue : (i : Unit) → family i
opaque sectionAnchor {B : Unit → Type} : ((i : Unit) → B i) → Prop
axiom sectionLaw {B : Unit → Type} (f : (i : Unit) → B i) : sectionAnchor f
axiom sectionSeed : sectionAnchor sectionValue

run_meta do
  let sources ← #[``sectionLaw, ``sectionSeed].mapM source
  for guarded in [true, false] do
    let grounded ← withOptions (vampire.irGuardedSections.set · guarded) <|
      Instances.groundUnrepresentable sources [] (limit := 1)
    checkGrounded grounded
    unless grounded.size == (if guarded then 3 else 2) && grounded[0]!.name != ``sectionLaw &&
        !grounded[0]!.statement.isForall && grounded.any (·.statement.isForall) == guarded do
      throwError "expected a specific instance and an additional section variant when enabled"

opaque joinTerms : Nat → Nat → Nat
opaque seesTerm : Nat → Prop

-- Each level reuses the same child expression twice. Grounding should visit
-- the shared subterms without losing the useful instance in the other facts.
run_meta do
  let shared := (List.range 16).foldl (fun child _ => mkApp2 (mkConst ``joinTerms) child child)
    (mkNatLit 0)
  let goal : Source :=
    { name := `shared, role := .negatedConjecture, statement := mkApp (mkConst ``seesTerm) shared }
  let sources := (← #[``ab, ``start].mapM source).push goal
  let before ← IO.getNumHeartbeats
  let facts ← Instances.groundUnrepresentable sources []
  unless (← IO.getNumHeartbeats) - before < 100000 do
    throwError "grounding revisited shared expression subterms"
  checkGrounded (facts.filter (·.name != goal.name))
  let expected ← inferType (mkApp2 (mkConst ``ab) (mkNatLit 1) (mkConst ``x))
  unless ← facts.anyM (fun fact => isDefEq fact.statement expected) do
    throwError "grounding lost the useful specialization"

namespace MatchedFields

structure Box (n : Nat) where
  value : Fin n

axiom probe : (n : Nat) → Box n → Prop
axiom introBox (n : Nat) (x : Box n) : probe n x
axiom one : Box 1
axiom two : Box 2

-- Reproduce the intermediate term produced by matching a projection.
-- Both constructor applications have inferred result type `Box 2`. Only
-- the second has a field that checks against `Fin 2`.
run_meta do
  let rule ← source ``introBox
  let index := mkNatLit 2
  for (n, x) in [(1, ``one), (2, ``two)] do
    let field := mkApp2 (mkConst ``Box.value) (mkNatLit n) (mkConst x)
    let candidate := mkApp2 (mkConst ``Box.mk) index field
    let observation : Source :=
      { name := `observed, statement := mkApp2 (mkConst ``probe) index candidate }
    let facts ← Instances.specializeAgainst rule #[observation] []
    for fact in facts do
      check fact.statement
      let some pf := fact.proof? | throwError "expected a proof"
      check pf
    if n == 2 && !facts.any (·.statement == observation.statement) then
      throwError "a well-typed constructor did not instantiate the fact"

end MatchedFields

end GroundingWorklistTests
