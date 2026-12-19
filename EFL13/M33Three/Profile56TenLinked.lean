module
public import EFL13.M33Three.Profile56FromTrees
public import EFL13.M33Three.ProfileAfterLinked
public import EFL13.M33Three.TenTwoClosed
@[expose] public section

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three.Outside

/-- Within the 56 residual rows, any ten-triple counterexample has a triple joining two points of triple degree at least three. -/
theorem thirteen_after_56_ten_linked
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingWithoutFiveFour Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q →
      PureRestrictions Q →
      ((∀ L∈Q, L.card≤3) → count Q 3 = 10 → Linked Q 2) →
      Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_five_four
  intro Q sz lin cov cap member a b s one nr
  by_cases col : Colorable Q
  · exact col
  have rest := restrict_pure sz lin cov col
  apply remaining Q sz lin cov cap member a b s one nr rest
  intro pureQ t
  by_contra absent
  exact col (EFL13M33Three.TenTwoGrowth.ten_unlinked_colourable lin t sz pureQ absent)
end Erdos19
