module
public import EFL13.TwentyThreeCases
public import EFL13.ExactTwentyTwo
public import EFL13.BuitenGewicht23
public import EFL13.DrieVijven23
public import EFL13.TwoFives23.Result
@[expose] public section

namespace EFL13Geometry

/-- All 13-point exact linear spaces with up to 23 lines are 13-colourable. -/
theorem exact_at_most_twenty_three (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (small : Q.card ≤ 23) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 22
  · exact exact_at_most_twenty_two Q size linear cover prior
  · exact exact_at_twenty_three_of_profiles Q size linear cover (by omega)
      (fun cap p t q f => EFLTwoFivesM23.m23_p4_t16_q1_f2_colorable Q size linear cover cap p t q f)
      (fun cap p t q f => m23_p5_t13_q4_f1_colorable size linear cover cap p t q f)
      (fun cap p t q f => EFL13M23F3.m23_p6_t14_q0_f3_colorable size linear cover cap p t q f)

end EFL13Geometry
