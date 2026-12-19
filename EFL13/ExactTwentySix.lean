module
public import EFL13.ExactTwentyFive
public import EFL13.TwentySixCases
public import EFL13.M26One.Result
public import EFL13.M26Three.M26ThreeQuads
public import EFL13.M26Five.M26FiveQuads
@[expose] public section

namespace EFL13Geometry

/-- Every exact space on thirteen points with at most twenty-six lines is colourable. -/
theorem exact_at_most_twenty_six (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (small : Q.card ≤ 26) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 25
  · exact exact_at_most_twenty_five Q size linear cover prior
  · apply exact_at_twenty_six_of_three_profiles Q size linear cover (by omega)
    · exact EFLM26OneQuad.m26_p5_t19_q1_f1_colorable Q size linear cover
    · exact EFL13M26ThreeQuads.m26_p8_t14_q3_f1_colorable size linear cover
    · exact EFL13M26FiveQuads.m26_p11_t9_q5_f1_colorable size linear cover

end EFL13Geometry
