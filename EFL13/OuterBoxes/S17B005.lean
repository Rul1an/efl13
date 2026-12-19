module
public import EFL13.OuterBoxes.S17B004
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0079 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285748643070016913580640017685454746064642198077204202 (by decide +kernel)

theorem N0080 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0077,N0078,N0079,True.intro⟩

theorem N0081 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0076,N0080,True.intro⟩

theorem N0082 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 1 [(129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0058,N0072,N0081,True.intro⟩

theorem N0083 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3675245557625982047890762245860070578864362275038030888145 (by decide +kernel)

theorem N0084 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26504433755669278678561075773355090044769490798511077533 (by decide +kernel)

theorem N0085 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21506137813725988613452998074693035936513806418910037480 (by decide +kernel)

theorem N0086 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0083,N0084,N0085,True.intro⟩

theorem N0087 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21211505926966926540950008071501868381102563782554429148 (by decide +kernel)

theorem N0088 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 218723878672069819314397331692384308118711113156070084 (by decide +kernel)

theorem N0089 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248836748441639498847434828768460685442099699056526918 (by decide +kernel)

theorem N0090 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0087,N0088,N0089,True.intro⟩

theorem N0091 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28577322018325059026318854280567187214447472791666525313 (by decide +kernel)

theorem N0092 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288449895134134385998951587810049261943945278482742679 (by decide +kernel)

theorem N0093 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 214424387930174738298093780692338428914918103354625699 (by decide +kernel)

theorem N0094 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0091,N0092,N0093,True.intro⟩

end EFLOuterBoxes.S17
