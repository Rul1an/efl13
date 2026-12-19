module
public import EFL13.M33Three.ProfileAfterFiveFour
public import EFL13.M33Three.PairProofVijfSnijdend.Conclusion
@[expose] public section

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion

theorem thirteen_after_five_four
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingWithoutFiveFour Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_from_56_profiles_and_touch EFLPairProofVijfSnijdend.complete remaining
end Erdos19
