module
public import EFL13.Submission79K8
public import EFL13.Rank5Local.DegenW
@[expose] public section

namespace EFL13Geometry
open Finset LL EFLA5 EFL13Rank5
/-- All Pr edges terminate at the unique H67 point whenever Pr is nonempty. -/
def wStarPr5 (Q : Family) : Prop := ∃ (L : Line) (M0 : Family), L ∈ Q ∧ L.card = 5 ∧
  (∀ M ∈ Q, M ≠ L → M.card ≤ 4) ∧ (H67 Q L).card ≤ 1 ∧ M0 ⊆ Out Q L ∧
  (∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N) ∧ (∀ e ∈ PrRule Q L M0, e.2 ∈ H67 Q L) ∧ ¬ A5 Q L M0

theorem wStarPr5_color {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (h : wStarPr5 Q) : EFL13Completion.Colorable Q := by
  obtain ⟨L,M0,l,sz,short,hH,sub,dis,empty,good⟩ := h
  exact EFLDegenW.a4_wster ⟨size,lin,cov⟩ l sz short hH sub dis empty good
end EFL13Geometry

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_of_seventy_nine_outside_k8_and_w_star
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → Pending79 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ wStarPr5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_seventy_nine_outside_k8
  intro Q sz lin cov cap mem a b small one
  by_cases casePr : wStarPr5 Q
  · exact wStarPr5_color sz lin cov casePr
  · exact remaining Q sz lin cov cap mem a b small one casePr
end Erdos19
