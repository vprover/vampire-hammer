import VampireHammer.Export.Premises
import Mathlib.Combinatorics.Quiver.Basic

open Lean Meta Elab Tactic VampireHammer.Export.Internal

set_option linter.unusedTactic false

elab "expect_object_laws " raw:num copies:num " [" expected:term,* "]" : tactic => withMainContext do
  let projected ← withLocalDeclD `negatedGoal (← mkAppM ``Not #[mkConst ``True]) fun negation => do
    let parts ← IO.mkRef none
    let (facts, _) ← enrichFacts { lemmas := #[], inhabitants := #[] } negation.fvarId!
      (parts? := some parts)
    let some parts ← parts.get | return facts
    return parts.structureLaws
  let specialized := projected.filter fun fact => match fact.deriv with
    | .leaf label => label.contains " at objects from ".toSlice
    | _ => false
  unless projected.size - specialized.size == raw.getNat do
    throwError "expected {raw.getNat} raw projected laws, got {projected.size - specialized.size}"
  unless specialized.size == copies.getNat do
    throwError "expected {copies.getNat} specialized laws, got {specialized.size}"
  for expected in expected.getElems do
    let type ← elabTerm expected none
    unless ← specialized.anyM (fun fact => isDefEq fact.type type) do
      throwError "no specialization has type {type}"
  for fact in specialized do
    if fact.proof.hasMVar || fact.type.hasMVar then throwError "specialization contains metavariables"
    Meta.check fact.proof
    unless ← isDefEq (← inferType fact.proof) fact.type do
      throwError "the specialization does not prove its projected law"

private structure HomLaw (α : Type u) [Quiver.{v} α] (P : Prop) : Type where
  path : ∀ a b c : α, Quiver.Hom a b → Quiver.Hom b c → P

-- Preserve the raw law by default. When enabled, both hom types anchor the
-- specialized path law while its morphism arguments stay universally bound.
example {α : Type u} [Quiver.{v} α] (P : Prop) (_law : HomLaw α P)
    (a b c : α) (_f : Quiver.Hom a b) (_g : Quiver.Hom b c) : True := by
  expect_object_laws 1 0 []
  set_option vampire.objectLaws true in
    expect_object_laws 1 1 [Quiver.Hom a b → Quiver.Hom b c → P]
  set_option vampire.objectLaws true in
    set_option vampire.onlyFacts true in
      expect_object_laws 0 0 []
  trivial

private opaque Lane (_family : Bool) (_i _j _k : Nat) : Type := Nat
private opaque OtherLane (_family : Bool) (_i _j _k : Nat) : Type := Nat

private structure LaneLaw (P : Prop) : Type where
  path : ∀ i j k l : Nat, Lane true i j i → Lane true j k l → P

set_option vampire.objectLaws true

-- This family has three indices and a fixed parameter. The first type uses
-- its initial index twice and the second must start at the joined index.
example (P : Prop) (_law : LaneLaw P) (a b c d : Nat)
    (_first : Lane true a b a) (_second : Lane true b c d) : True := by
  expect_object_laws 1 1 [Lane true a b a → Lane true b c d → P]
  trivial

example (P : Prop) (_law : LaneLaw P) (a b c d : Nat)
    (_first : Lane true a b a) (_wrongFamily : OtherLane true b c d)
    (_wrongParameter : Lane false b c d) (_disconnected : Lane true c a d) : True := by
  expect_object_laws 1 0 []
  trivial

example (P : Prop) (_law : LaneLaw P) (a b c d : Nat)
    (_wrongRepeatedIndex : Lane true a b c) (_second : Lane true b c d) : True := by
  expect_object_laws 1 0 []
  trivial

example (P : Prop) (_law : LaneLaw P) : True := by
  expect_object_laws 1 0 []
  trivial

private structure SingleLaneLaw (P : Prop) : Type where
  lane : ∀ i j k : Nat, Lane true i j k → P

-- Four anchored tuples give three specializations for one projected law.
example (P : Prop) (_law : SingleLaneLaw P) (a b c d : Nat)
    (_a : Lane true a a a) (_b : Lane true b b b) (_c : Lane true c c c)
    (_d : Lane true d d d) : True := by
  expect_object_laws 1 3 []
  trivial

-- The collector stops after twelve copies and still retains the fifth raw law.
example (P : Prop) (_l₁ _l₂ _l₃ _l₄ _l₅ : SingleLaneLaw P) (a b c d : Nat)
    (_a : Lane true a a a) (_b : Lane true b b b) (_c : Lane true c c c)
    (_d : Lane true d d d) : True := by
  expect_object_laws 5 12 []
  trivial
