import VampireHammer
import Mathlib.RingTheory.RootsOfUnity.Basic

set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"
set_option vampire.cache false
set_option vampire.diskCache false
set_option vampire.directProof false
set_option vampire.parallel false
set_option vampire.timeLimit 3
set_option trace.vampire.routes true

namespace CompositionLawTests

set_option vampire.outputPath "artifacts/injective-composition-roots.p" in
example {M : Type u} [CommMonoid M] {n : ℕ} :
    Function.Injective (fun x : rootsOfUnity n M => x.val.val) := by
  vampire only [Function.Injective.comp, Subtype.val_injective, Units.val_injective]

set_option vampire.outputPath "artifacts/injective-composition-tagged.p" in
example {α β : Type} (tag : Bool) (inner : α → β) (outer : Bool → β → α)
    (inside : Function.Injective inner) (outside : Function.Injective (outer tag)) :
    Function.Injective (inner ∘ outer tag ∘ inner) := by
  vampire only [inside, outside, Eq.refl tag]

example (encode other : Bool → Bool) (h : Function.Injective encode)
    (missing : Function.Injective other) : Function.Injective (encode ∘ other) := by
  fail_if_success vampire only [h]
  exact h.comp missing

example (encode wrap : Nat → Nat) (he : Function.Injective encode)
    (hw : Function.Injective wrap) : Function.Injective (encode ∘ wrap) := by
  vampire only [*]

set_option vampire.outputPath "artifacts/surjective-composition.p" in
example {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  vampire only [hf, hg]

private def PreservesZero (f : Nat → Nat) : Prop := ∀ x, x = 0 → f x = 0

set_option vampire.outputPath "artifacts/preserves-zero-composition.p" in
example (f g : Nat → Nat) (hf : PreservesZero f) (hg : PreservesZero g) :
    PreservesZero (g ∘ f) := by
  vampire only [hf, hg]

private def SendsFalseToTrue (f : Bool → Bool) : Prop :=
  ∀ b, b = false → f b = true

private theorem notSendsFalseToTrue : SendsFalseToTrue Bool.not := by
  intro b hb
  subst b
  rfl

example : ¬ SendsFalseToTrue (Bool.not ∘ Bool.not) := by
  intro h
  exact Bool.noConfusion (h false rfl)

set_option vampire.timeLimit 1 in
set_option vampire.outputPath "artifacts/nonclosed-composition.p" in
example (unselected : SendsFalseToTrue (Bool.not ∘ Bool.not)) :
    SendsFalseToTrue (Bool.not ∘ Bool.not) := by
  fail_if_success vampire only [notSendsFalseToTrue]
  exact unselected

end CompositionLawTests
