module
public import EFL13.OuterBoxes.S17B008
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0143 : CoverNode space [80, 96, 192] 1 [(136, 0), (130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3161608403057928848609886723970133031650692602376592092012 (by decide +kernel)

theorem N0144 : CoverNode space [80, 96, 192] 1 [(136, 1), (130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21316254502774544053987968469523118890272621881709216496 (by decide +kernel)

theorem N0145 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 20576622887467482396169140142391007653645955271650298746 (by decide +kernel)

theorem N0146 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0143,N0144,N0145,True.intro⟩

theorem N0147 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24680994417943860064799101038794791607520309917807059804 (by decide +kernel)

theorem N0148 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0146,N0147,True.intro⟩

theorem N0149 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28713586535899601088858458435844762191482596769716535193 (by decide +kernel)

theorem N0150 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255262004184270062537148275201783790332284972754944 (by decide +kernel)

theorem N0151 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0149,N0150,True.intro⟩

theorem N0152 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0148,N0151,True.intro⟩

theorem N0153 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8290255519472371710332777690522943900959954803312086207139 (by decide +kernel)

theorem N0154 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36229200632809537534640575619110935970719872347494149574 (by decide +kernel)

theorem N0155 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22675695999112564245925055157021803232324317464304839237 (by decide +kernel)

theorem N0156 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0153,N0154,N0155,True.intro⟩

theorem N0157 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48153938476048148395880288072074657034498382631180884571 (by decide +kernel)

theorem N0158 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133931064088758949189715885150383636322526957718997534 (by decide +kernel)

end EFLOuterBoxes.S17
