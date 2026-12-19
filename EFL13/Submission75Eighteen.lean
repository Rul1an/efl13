module
public import EFL13.Submission75
public import EFL13.Outer8Keys.Four
@[expose] public section
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_five31_with_eighteen (low : ∀ n ∈ EFLOuter8Keys.remaining18, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingFive31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_after_five31_with_keys (EFLOuter8Keys.four_more low) remaining
end Erdos19
