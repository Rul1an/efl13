module
public import EFL13.TwentyOneCases
public import EFL13.VierQuads21
@[expose] public section

namespace EFL13Geometry
/-- The remaining universal colouring needed at 21 lines, in its exact domain. -/
theorem twenty_one_from_six_quads (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (hm : Q.card = 21)
    (six : (∀ L ∈ Q, L.card ≤ 5) → count Q 4 = 6 → count Q 5 = 1 → EFL13Completion.Colorable Q) :
    EFL13Completion.Colorable Q :=
  exact_at_twenty_one_of_two_profiles Q size linear cover hm
    (fun cap p t q f => m21_p2_t14_q4_f1_colorable size linear cover cap p t q f) six

end EFL13Geometry
