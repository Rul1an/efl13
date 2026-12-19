module
public import EFL13.PairCompletion
public import EFL13.AnchorShape
public import EFL13.SevenQuad.Result
public import EFL13.SixQuad.Q6Final
public import EFL13.TwoFivesTwoQuads.Result
@[expose] public section

namespace EFL13Geometry

theorem color_of_certified_anchor (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (shape : certifiedAnchorShape (count Q 4) (count Q 5)) : EFL13Completion.Colorable Q := by
  rcases shape with ⟨f, q | q⟩ | ⟨f, q⟩
  · exact EFLQ6.type16_colour Q size linear cap f q
  · exact EFLSevenQuads.one_five_seven_quads Q size linear cap f q
  · exact EFLTwoFivesTwoQuads.two_fives_two_quads Q size linear cap f q

end EFL13Geometry
