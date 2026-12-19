module
public import EFL13.Outer8Keys.Seven
@[expose] public section
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_with_twenty_two_low_spaces (low : ∀ n ∈ EFLOuter8Keys.rest, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter36 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_after_m36_keys (EFLOuter8Keys.reduce low) remaining
end Erdos19
