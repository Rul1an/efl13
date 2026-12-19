module
public import EFL13.OuterBoxes.S16B003
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0063 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0060,N0061,N0062,True.intro⟩

theorem N0064 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48542091836037071953292270622280765461423269382824341548 (by decide +kernel)

theorem N0065 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282241478445854540065147170404781325900847977070504277 (by decide +kernel)

theorem N0066 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285499483831099987810657811838242953692301300385465673 (by decide +kernel)

theorem N0067 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0064,N0065,N0066,True.intro⟩

theorem N0068 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0063,N0067,True.intro⟩

theorem N0069 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 1 [(129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0052,N0059,N0068,True.intro⟩

theorem N0070 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3684325125473594415869139203990648223840235790061241723621 (by decide +kernel)

theorem N0071 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24747098029792256447367162695964976468687391228252461941 (by decide +kernel)

theorem N0072 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21506137809033198732905151370883912307209925380436789660 (by decide +kernel)

theorem N0073 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0070,N0071,N0072,True.intro⟩

theorem N0074 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21211505926966926540950008043863975952292929376047571597 (by decide +kernel)

theorem N0075 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268011830394981475590578383121533609427180997978067352 (by decide +kernel)

theorem N0076 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133796961990895407993467591502205130246130758662293692 (by decide +kernel)

theorem N0077 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0074,N0075,N0076,True.intro⟩

theorem N0078 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28577322019018122374631154353788506261903743652026551664 (by decide +kernel)

end EFLOuterBoxes.S16
