module
public import EFL13.SingleCase21
public import EFL13.SixQuad.Q6Final
@[expose] public section

namespace EFL13Geometry

/-- All exact linear spaces with up to 21 lines on 13 points are 13-colourable. -/
theorem exact_at_most_twenty_one (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (hm : Q.card ≤ 21) : EFL13Completion.Colorable Q := by
  by_cases prior : Q.card ≤ 20
  · exact exact_at_most_twenty Q size linear cover prior
  · exact twenty_one_from_six_quads Q size linear cover (by omega)
      (fun cap q f => EFLQ6.type16_colour Q size linear cap f q)

end EFL13Geometry
