import FixedPremiseEval

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"

inductive EvalPacket : Bool → Type where
  | payload : Nat → EvalPacket true
  | empty : EvalPacket false

theorem fixedIndexedInversion (packet : EvalPacket true) :
    ∃ n : Nat, packet = EvalPacket.payload n := by
  fixed_premises [] using (by
    cases packet with
    | payload n => exact ⟨n, rfl⟩)
