module
public import EFL13.M31One.After31
public import EFL13.Rank5Local.NonRest
@[expose] public section
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_m31_and_nonrest
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_m31_one_quad
  intro Q sz lin cov cap mem a b small one _
  by_cases nr : nonRest5 Q
  · exact nonRest5_color sz lin cov nr
  · exact remaining Q sz lin cov cap mem a b small one nr
end Erdos19
