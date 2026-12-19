module
public import EFL13.ExactTwentyThree
public import EFL13.TwentyFourCases
public import EFL13.TwoFives24
public import EFL13.DrieQuadsHard
public import EFL13.VijfQuads24
@[expose] public section

namespace EFL13Geometry

/-- All 13-point exact linear spaces with up to 24 lines admit a 13-colouring. -/
theorem exact_at_most_twenty_four (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (small : Q.card ≤ 24) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 23
  · exact exact_at_most_twenty_three Q size linear cover prior
  · apply exact_at_twenty_four_of_profiles Q size linear cover (by omega)
    · exact fun cap p _t q f _meet => EFL13Pencils.two_fives_few_pairs
        ⟨size,linear,cover⟩ cap (by omega) q f
    · exact fun cap p t q f => m24_p5_t15_q3_f1_colorable size linear cover cap p t q f
    · exact fun cap p t q f => EFL13M24FiveQuads.m24_p8_t10_q5_f1_colorable size linear cover cap p t q f

end EFL13Geometry
