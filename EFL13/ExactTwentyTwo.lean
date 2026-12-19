module
public import EFL13.ExactTwentyOne
public import EFL13.TwentyTwoCases
public import EFL13.TwoFivesTwoQuads.Result
public import EFL13.SevenQuad.Result
public import EFL13.BuitenGewicht23
@[expose] public section

namespace EFL13Geometry

/-- All exact linear spaces with up to 22 lines on 13 points are 13-colourable. -/
theorem exact_at_most_twenty_two (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (hm : Q.card ≤ 22) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 21
  · exact exact_at_most_twenty_one Q size linear cover prior
  · have eq : Q.card = 22 := by omega
    exact exact_at_twenty_two_of_profiles Q size linear cover eq
      (fun cap f q => EFLTwoFivesTwoQuads.two_fives_two_quads Q size linear cap f q)
      (fun cap p q f => EFL13Geometry.m22_p5_t11_q5_f1_colorable size linear cover cap p q f eq)
      (fun cap f q => EFLSevenQuads.one_five_seven_quads Q size linear cap f q)

end EFL13Geometry
