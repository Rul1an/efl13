module
public import EFL13.ExactTwentyFour
public import EFL13.TwentyFiveCases
public import EFL13.M25Two.M25TwoQuads
public import EFL13.TwoFives25.Result
public import EFL13.ThreeFives25.Result
public import EFL13.M25OneFive
@[expose] public section

namespace EFL13Geometry

/-- All exact linear spaces with thirteen points and at most twenty-five lines. -/
theorem exact_at_most_twenty_five (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (small : Q.card ≤ 25) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 24
  · exact exact_at_most_twenty_four Q size linear cover prior
  · apply exact_at_twenty_five_of_profiles Q size linear cover (by omega)
    · exact EFL13M25TwoQuads.m25_p5_t17_q2_f1_colorable size linear cover
    · exact EFLTwoFivesM25.m25_p7_t15_q1_f2_colorable Q size linear cover
    · exact EFL13M25.m25_p8_t12_q4_f1_colorable size linear cover
    · exact EFLThreeFivesM25.m25_p9_t13_q0_f3_colorable Q size linear cover

end EFL13Geometry
