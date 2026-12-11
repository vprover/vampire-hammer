import VampireHammer
import VampireHammer.IR.IndexedInversion

open Lean Meta VampireHammer.IR

namespace IndexedInversionTests

inductive Kind where
  | number
  | choice
  | empty

inductive Packet : Kind → Type where
  | number : Nat → Packet .number
  | yes : Packet .choice
  | no : Bool → Packet .choice

private axiom numberObservation : ∀ x : Packet .number, x = x
private axiom emptyObservation : ∀ x : Packet .empty, x = x
private axiom choiceObservation : ∀ x : Packet .choice, x = x
private axiom packetPredicate : Packet .empty → Prop

private def observation (name : Name) : MetaM Source := do
  return {name, statement := (← getConstInfo name).type}

run_meta do
  let sources ← #[``numberObservation, ``choiceObservation, ``emptyObservation].mapM observation
  let (facts, witnesses) ← IndexedInversion.derive sources
  unless facts.size == 2 && witnesses.size == 1 do
    throwError "expected two inversion laws and a single-branch witness"
  for fact in facts do
    let some proof := fact.proof? | throwError "missing inversion certificate"
    Meta.check proof
    unless ← isDefEq (← inferType proof) fact.statement do throwError "invalid inversion certificate"
  let witness := witnesses[0]!
  let expected := mkApp (mkConst ``Packet) (mkConst ``Kind.number)
  unless ← isDefEq (← inferType witness) expected do throwError "expected a number packet witness"
  unless witness.getAppFn.isConstOf ``Packet.number do throwError "expected a constructor witness"
  let (disabled, values) ← withOptions (vampire.irIndexedInversion.set · false) <|
    IndexedInversion.derive sources
  unless disabled.isEmpty && values.isEmpty do throwError "disabled inversion added output"

run_meta do
  withLocalDeclD `impossible (mkApp (mkConst ``Packet) (mkConst ``Kind.empty)) fun _ => do
    let (facts, witnesses) ← IndexedInversion.derive #[]
    unless facts.size == 1 && witnesses.isEmpty && facts[0]!.statement.isConstOf ``False do
      throwError "expected a contradiction from an actual value in an empty fiber"
    Meta.check facts[0]!.proof?.get!

run_meta do
  let fiber := mkApp (mkConst ``Packet) (mkConst ``Kind.empty)
  let function ← mkArrow (mkConst ``Unit) fiber
  withLocalDeclD `f function fun f => do
    let statement := mkApp (mkConst ``packetPredicate) (mkApp f (mkConst ``Unit.unit))
    withLocalDeclD `h statement fun h => do
      let (facts, _) ← IndexedInversion.derive #[{name := `h, statement, proof? := some h}]
      unless facts.size == 1 && facts[0]!.statement.isConstOf ``False do
        throwError "expected a contradiction from an indexed value in a selected source"
      let (facts, _) ← IndexedInversion.derive #[]
      unless facts.isEmpty do throwError "used a term from an excluded hypothesis"

run_meta do
  withLocalDeclD `kind (mkConst ``Kind) fun kind =>
  withLocalDeclD `packet (mkApp (mkConst ``Packet) kind) fun _ => do
    let (facts, witnesses) ← IndexedInversion.derive #[]
    unless facts.size == 1 && witnesses.isEmpty do
      throwError "expected packed coverage without witnesses at an unknown index"
    Meta.check facts[0]!.proof?.get!
    for ctor in [``Packet.number, ``Packet.yes, ``Packet.no, ``PSigma.mk] do
      unless (facts[0]!.statement.find? (·.isConstOf ctor)).isSome do
        throwError "packed coverage is missing {ctor}"

inductive PolyPacket (α : Type u) : Bool → Type u where
  | payload : α → PolyPacket α true
  | empty : PolyPacket α false

run_meta do
  withLocalDeclD `α (mkSort (Level.succ (.param `u))) fun α =>
  withLocalDeclD `packet (mkApp2 (mkConst ``PolyPacket [.param `u]) α (mkConst ``Bool.true)) fun _ => do
    let (_, values) ← IndexedInversion.derive #[]
    let types ← values.mapM inferType
    unless ← types.anyM (isDefEq · α) do
      throwError "expected a payload witness without any independent inhabitant"

set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 2

example (x : Packet .number) : ∃ n : Nat, x = Packet.number n := by
  vampire only []

example (x : Packet .choice) : x = Packet.yes ∨ ∃ b : Bool, x = Packet.no b := by
  vampire only []

example (x : Packet .empty) : False := by
  vampire only []

example {α : Type u} (packet : PolyPacket α true) : ∃ payload : α, packet = .payload payload := by
  vampire only []

example {α : Type u} {k : Bool} (packet : PolyPacket α k) :
    (∃ payload, k = true ∧
      PSigma.mk (β := PolyPacket α) k packet = ⟨true, .payload payload⟩) ∨
    (k = false ∧ PSigma.mk (β := PolyPacket α) k packet = ⟨false, .empty⟩) := by
  vampire only []

set_option vampire.directProof false in
example {ι : Sort u} {F : ι → Sort v} {i j : ι} (x : F i) (y : F j) :
    (PSigma.mk i x : PSigma F) = PSigma.mk j y ↔ i = j ∧ HEq x y := by
  vampire only [PSigma.mk.inj]

set_option vampire.directProof false in
example {ι : Type u} {F : ι → Type v} {i j : ι} (x : F i) (y : F j) :
    (Sigma.mk i x : Sigma F) = Sigma.mk j y ↔ i = j ∧ HEq x y := by
  vampire only [Sigma.mk.inj]

private theorem subtypeExt {ι : Sort u} {α : Sort v} {p : ι → α → Prop} :
    ∀ {x y : PSigma (fun i => {a : α // p i a})},
      x.fst = y.fst → x.snd.val = y.snd.val → x = y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

set_option vampire.directProof false in
example {ι : Sort u} {α : Sort v} {p : ι → α → Prop}
    (x y : PSigma (fun i => {a : α // p i a})) :
    x = y ↔ x.fst = y.fst ∧ x.snd.val = y.snd.val := by
  vampire only [Eq.symm, subtypeExt]

end IndexedInversionTests
