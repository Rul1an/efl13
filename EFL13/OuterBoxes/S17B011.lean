module
public import EFL13.OuterBoxes.S17B010
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0175 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130616487907741052280685641912578780919734863032460096 (by decide +kernel)

theorem N0176 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0173,N0174,N0175,True.intro⟩

theorem N0177 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22843317677098543287600037814825499317452748713170388498 (by decide +kernel)

theorem N0178 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248836731104584395871533944634928578291390041224832359 (by decide +kernel)

theorem N0179 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292061355462813617995197380863263341416828867895269438 (by decide +kernel)

theorem N0180 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0177,N0178,N0179,True.intro⟩

theorem N0181 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0169,N0172,N0176,N0180,True.intro⟩

theorem N0182 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24680993685453280851412980653684448462354116116878278248 (by decide +kernel)

theorem N0183 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 198586767728288754567917480011020705476184527534560363 (by decide +kernel)

theorem N0184 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0182,N0183,True.intro⟩

theorem N0185 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255079945023963270147345678328933255952195107096132 (by decide +kernel)

theorem N0186 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1717549035234792241749709133128694360996678825592800 (by decide +kernel)

theorem N0187 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0185,N0186,True.intro⟩

theorem N0188 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288449895134134385836436041589613978705695078123777383 (by decide +kernel)

theorem N0189 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917513245904076308438949122289013899477245344223 (by decide +kernel)

theorem N0190 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0188,N0189,True.intro⟩

end EFLOuterBoxes.S17
