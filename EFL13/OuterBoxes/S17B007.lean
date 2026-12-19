module
public import EFL13.OuterBoxes.S17B006
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0111 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1470209221190690642527202398007100092235343814579552 (by decide +kernel)

theorem N0112 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1689345693386885936279757606654761683201072026223879 (by decide +kernel)

theorem N0113 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0110,N0111,N0112,True.intro⟩

theorem N0114 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0109,N0113,True.intro⟩

theorem N0115 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22095104922420710381684105085469547048398195419170470778 (by decide +kernel)

theorem N0116 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130740265813140298113869494905076775049705042641411668 (by decide +kernel)

theorem N0117 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283891155347581238201683579019134753824293165845359057 (by decide +kernel)

theorem N0118 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0115,N0116,N0117,True.intro⟩

theorem N0119 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288449882242275689285597248882206003664589066616912527 (by decide +kernel)

theorem N0120 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1418011426109079801400276813733859886971991695603153 (by decide +kernel)

theorem N0121 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1689346058013245249702523891893738527585454829869945 (by decide +kernel)

theorem N0122 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0119,N0120,N0121,True.intro⟩

theorem N0123 : CoverNode space [136, 80, 96, 192] 4 [(130, 0), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158367174909568041042750132513154315601914437924121319 (by decide +kernel)

theorem N0124 : CoverNode space [136, 80, 96, 192] 4 [(130, 1), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1070391518338859536613440154799629881383294825472244 (by decide +kernel)

theorem N0125 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1265093614739466458648228724141007520899502158077096 (by decide +kernel)

theorem N0126 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0123,N0124,N0125,True.intro⟩

end EFLOuterBoxes.S17
