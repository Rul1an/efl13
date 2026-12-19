module
public import EFL13.TwoAnchors
public import EFL13.TwoDeficit
@[expose] public section

namespace EFLIntervals
open EFLPairs.Exact13
theorem two_anchor_input : TwoAnchorInput :=
  fun F size linear _cover few => at_most_two F size linear few

/-- All exact thirteen-point families at 71 or at least 73 lines have a proper colouring. -/
theorem top_band (F : EFLPairs.Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : EFL13Geometry.Linear F) (cover : EFL13Geometry.Covers F)
    (count : F.card = 71 ∨ 73 ≤ F.card) : ∃ c, EFLPairs.Proper F c :=
  colour_top_band two_anchor_input F size linear cover count

end EFLIntervals
