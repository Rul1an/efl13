module
public import EFL13.M34Double.TwoColor
public import EFL13.M34Low.Result
public import EFL13.RankThree33
public import EFL13.AnchorMatching
public import EFL13.ShortEightCases.PackedSevenOrbit
public import EFL13.FiveQuadOrbits
@[expose] public section

namespace EFL13Geometry
open EFLShortQuadNine

def additionalShortCase (Q : Family) : Prop :=
  ((∀ L ∈ Q, L.card ≤ 3) ∧ (EFL13M32Pairs.T Q).card ≤ 23 ∧
      ∃ x, 3 * EFLThreeFivesM25.deg (EFL13M32Pairs.P Q) x = 2 * (EFL13M32Pairs.P Q).card) ∨
  ((∀ L ∈ Q, L.card ≤ 3) ∧ (∀ x, EFLThreeFivesM25.deg (EFL13M32Pairs.P Q) x ≤ 4) ∧
    (EFLM32Low.hubs (EFL13M32Pairs.P Q)).card ≤ 3) ∨
  ((∀ L ∈ Q, L.card ≤ 3) ∧ count Q 2 = 12 ∧ (EFL13M32Pairs.T Q).card ≤ 23 ∧
      ∃ a b, a ≠ b ∧ EFLThreeFivesM25.deg (EFL13M32Pairs.P Q) a = 6 ∧ EFLThreeFivesM25.deg (EFL13M32Pairs.P Q) b = 6) ∨
  ((∀ L ∈ Q, L.card ≤ 3) ∧ count Q 2 = 12 ∧ count Q 3 ≤ 22 ∧
      (EFLM32Low.hubs (EFL13M32Pairs.P Q)).card = 6) ∨
  EFLAnchorOneOutside.matchingExterior Q ∨
  EFLFiveQuadOrbits.certified Q ∨
  (EFLShortEight.kindsWithTriple Q ∧ count Q 4 = 8 ∧ count Q 3 = 1 ∧ ∃ x, degree Q x = 0) ∨
  (EFLShortEight.kindsWithTriple Q ∧ count Q 4 = 8 ∧ count Q 3 ≤ 1 ∧
    (∀ x, 2 ≤ degree Q x) ∧ (atMostTwo Q).card ≤ 7) ∨
  (EFLShortEight.kindsWithTriple Q ∧ count Q 3 = 1 ∧ ∃ l : EFLShortEight.Label ≃ ↥(quads Q),
    EFLShortEight.openEdges l = EFLShortEight.edgesFromHoles 7) ∨
  (EFLShortEight.kindsWithTriple Q ∧ count Q 4 ≤ 8 ∧ count Q 3 ≤ 1 ∧
    (low Q).card ≤ 1 ∧ (atMostTwo Q).card ≤ 5)

theorem color_of_additional_short_case {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : additionalShortCase Q) :
    EFL13Completion.Colorable Q := by
  obtain ⟨rank,t,x,eq⟩ | ⟨rank,degree,hubs⟩ | ⟨rank,p,t,a,b,ab,da,db⟩ | ⟨rank,p,t,h6⟩ | matchCase | h | ⟨rank,q,t,x⟩ | ⟨rank,q,t,deg,few⟩ | ⟨rank,t,l,holes⟩ | ⟨rank,q,t,lo,mid⟩ := h
  · exact EFL13M32Pairs.extremal_hub_colorable ⟨size,linear,cover⟩ rank t eq
  · exact EFLM32Low.color_with_at_most_three_hubs Q ⟨size,linear,cover⟩ rank degree hubs
  · exact EFL13M34Double.two_six_hubs ⟨size,linear,cover⟩ rank p t ab da db
  · exact EFLM34Low.color_six_hubs Q ⟨size,linear,cover⟩ rank p t h6
  · exact EFLAnchorOneOutside.color_matching ⟨size,linear,cover⟩ matchCase
  · exact EFLFiveQuadOrbits.color size linear h
  · exact EFLShortEight.m36_eight_quads_with_isolated_point rank linear cover q t x
  · exact EFLShortEight.short_eight_nonisolated_seven rank linear cover q t deg few
  · exact EFLShortEight.m36_holes_seven_colorable rank linear cover t l holes
  · exact EFLShortEight.short_eight_colorable rank linear cover q t lo mid

end EFL13Geometry
