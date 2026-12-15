import VampireHammer

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.cache false
set_option vampire.diskCache false
set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.timeLimit 2
set_option trace.vampire.routes true

namespace ObservedProjectionTests

structure Codec (α β : Type) where
  encode : α → β
  other : α → β
  reflects : Function.Injective encode

-- Only the equation is selected. The certificate is a field of the
-- observed receiver, and its map must be the one used in the equation.
set_option vampire.outputPath "artifacts/observed-projection-encode.p" in
theorem observed (codec : Codec Bool Bool) (a b : Bool)
    (h : codec.encode a = codec.encode b) : a = b := by
  vampire only [h]

-- There really are codecs whose other map identifies distinct inputs.
def lossy : Codec Bool Bool := ⟨id, fun _ => false, fun {_ _} h => h⟩

example : lossy.other true = lossy.other false ∧ true ≠ false := by decide

set_option vampire.outputPath "artifacts/observed-projection-other.p" in
theorem other (codec : Codec Bool Bool) (a b : Bool)
    (h : codec.other a = codec.other b) (unselected : Function.Injective codec.other) : a = b := by
  fail_if_success vampire only [h]
  vampire only [h, unselected]

end ObservedProjectionTests
