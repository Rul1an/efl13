module
public import EFL13.M33Three.Profile56TenLinked
public import EFL13.M33Three.ProfileAfterLinked
public import EFL13.M33Three.TenTwoClosed
public import EFL13.M33Three.TenLinked54Closed
@[expose] public section


namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth

/-- Within the 56 residual rows, any pure ten-triple counterexample has a physical frame in four specified degree classes. -/
theorem thirteen_after_56_four_frames
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingWithoutFiveFour Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q →
      PureRestrictions Q →
      ((∀ L∈Q, L.card≤3) → count Q 3 = 10 → ∃ a b, OrderedHubs Q a b ∧
        (degree Q a,degree Q b) ∈ (linkedDegrees.erase (5,5)).erase (5,4) ∧
        ∃ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s) →
      Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_56_ten_linked
  intro Q sz lin cov cap member a b s one nr restriction _
  by_cases col : Colorable Q
  · exact col
  apply remaining Q sz lin cov cap member a b s one nr restriction
  intro pureQ t
  by_contra absent
  apply col
  apply ten_from_four_linked_classes lin t sz pureQ
  intro x y h xy root mem frame
  exact False.elim (absent ⟨x,y,h,xy,root,mem,frame⟩)
end Erdos19
