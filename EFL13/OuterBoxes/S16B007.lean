module
public import EFL13.OuterBoxes.S16B006
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0111 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1070391519172678379725062031984269304305802055099321 (by decide +kernel)

theorem N0112 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 736136963042474657698047288866200034470298012931002 (by decide +kernel)

theorem N0113 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0110,N0111,N0112,True.intro⟩

theorem N0114 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0105,N0109,N0113,True.intro⟩

theorem N0115 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 2 [(129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 2 [(129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0082,N0092,N0101,N0114,True.intro⟩

theorem N0116 : CoverNode space [129, 18, 66, 130, 80, 144, 96, 160] 1 [(65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 1 [(65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0069,N0115,True.intro⟩

theorem N0117 : CoverNode space [65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 65 0 [(33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0043,N0116,True.intro⟩

theorem N0118 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 872245255880076338096757070469802873564727719880491888316260 (by decide +kernel)

theorem N0119 : CoverNode space [80, 144, 96, 160] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7456692107659306593784195035591710890266301176842552521069 (by decide +kernel)

theorem N0120 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7396091882762938219318371839965216198135096592961295847141 (by decide +kernel)

theorem N0121 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0118,N0119,N0120,True.intro⟩

theorem N0122 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4469116773446997012768711268290326885121141509046660495949 (by decide +kernel)

theorem N0123 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26063491273031314778235401890822581336792077954448644128 (by decide +kernel)

theorem N0124 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0122,N0123,True.intro⟩

theorem N0125 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3811001475848242103657960265533334723945632852986104197705 (by decide +kernel)

theorem N0126 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40205859723341008529867195567539384534513969655186509396 (by decide +kernel)

end EFLOuterBoxes.S16
