module
public import EFL13.RankThree33
public import EFL13.M27.Result
public import EFL13.OneQuadSixPairs
public import EFL13.M26One.M28
public import EFL13.HighNine.Nine
public import EFL13.ThreeFives25.Result
public import EFL13.TwoFives25.Result
public import EFL13.TwoFives25.NoQuads
public import EFL13.QuadTen
public import EFL13.M25OneFive
@[expose] public section

namespace EFL13Geometry

/-- Independently checked families in the outer range. -/
def geometricOuterCase (Q : Family) : Prop :=
  ((∀ L ∈ Q, L.card ≤ 4) ∧ count Q 3 = 6 ∧ count Q 4 = 2 ∧
    (EFLOuterNine.longSupport Q).card ≤ 9) ∨
  ((∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 5) ∧
    count Q 5 = 3 ∧ count Q 2 ≤ 9) ∨
  ((∀ L ∈ Q, L.card ≤ 5) ∧ count Q 5 = 2 ∧ count Q 4 ≤ 1 ∧ count Q 2 ≤ 7) ∨
  (EFLShortQuadNine.kinds Q ∧ 10 ≤ count Q 4) ∨
  ((∀ L ∈ Q, L.card ≤ 5) ∧ count Q 2 = 8 ∧ count Q 3 = 12 ∧ count Q 4 = 4 ∧ count Q 5 = 1) ∨
  (count Q 2 ≤ 5 ∧ count Q 3 ≤ 21 ∧ (Q.filter (fun L => 4 ≤ L.card)).card ≤ 2) ∨
  ((∀ L ∈ Q, L.card ≤ 3) ∧ count Q 2 ≤ 11) ∨
  ((∀ L ∈ Q, L.card ≤ 4) ∧ count Q 4 ≤ 1 ∧ count Q 2 ≤ 6 ∧ count Q 3 ≤ 22) ∨
  ((∀ L ∈ Q, L.card ≤ 4) ∧ count Q 2 ≤ 6 ∧ count Q 3 ≤ 18 ∧ count Q 4 ≤ 3) ∨
  ((∀ L ∈ Q, L.card ≤ 4) ∧ count Q 2 ≤ 6 ∧ count Q 3 ≤ 21 ∧ count Q 4 ≤ 2)

theorem color_of_geometric_outer_case (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : geometricOuterCase Q) :
    EFL13Completion.Colorable Q := by
  obtain ⟨cap,six,two,support⟩ | ⟨rank,three,few⟩ | ⟨cap,two,quads,few⟩ |
    ⟨rank,many⟩ | ⟨cap,p,t,q,f⟩ | ⟨p,t,long⟩ | ⟨rank,p⟩ | ⟨rank,q,p,t⟩ | ⟨rank,p,t,q⟩ | ⟨rank,p,t,q⟩ := h
  · exact EFLOuterNine.color_56_48_6_2_small_support Q size linear cap six two support
  · exact EFLThreeFivesM25.three_fives_at_most_nine_pairs Q rank linear cover three few

  · by_cases zero : count Q 4 = 0
    · exact EFL13Pencils.two_fives_at_most_seven_pairs ⟨size,linear,cover⟩ cap few zero two
    · exact EFLTwoFivesM25.colour_of_pairs_le_seven Q size linear cover cap two (by omega) few
  · exact EFLQuadDeficit.color Q rank linear cover many
  · exact EFL13M25.m25_p8_t12_q4_f1_colorable size linear cover cap p t q f

  · exact EFLM26OneQuad.color_small_pair_and_long Q ⟨size,linear,cover⟩ p t long
  · exact EFL13M32Pairs.rank_three_eleven_pairs ⟨size,linear,cover⟩ rank p

  · exact EFLOddLines.one_quad_six_pairs Q ⟨size,linear,cover⟩ rank q p t

  · exact EFLM27Structural.color_six_pairs_three_quads ⟨size,linear,cover⟩ rank p t q

  · exact EFLM27Structural.color_six_pairs_two_quads ⟨size,linear,cover⟩ rank p t q

end EFL13Geometry
