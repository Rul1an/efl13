module
public import EFL13.OuterBoxes.S17B012
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0207 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22550170553790392751502738286555373358391365011682865857 (by decide +kernel)

theorem N0208 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130740265811167488019643440786600981603498853299252112 (by decide +kernel)

theorem N0209 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290328282749728789094913980863685551952182419334304571 (by decide +kernel)

theorem N0210 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0207,N0208,N0209,True.intro⟩

theorem N0211 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288449895134134385839932733286592265097665712487435537 (by decide +kernel)

theorem N0212 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917512905722154127405975776921243457404694518572 (by decide +kernel)

theorem N0213 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0211,N0212,True.intro⟩

theorem N0214 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130616487907741052145309305344308202911703095664394994 (by decide +kernel)

theorem N0215 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 763290517098087777923577839018855875057874208095278 (by decide +kernel)

theorem N0216 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961562182713539391747024127086035618481976829194 (by decide +kernel)

theorem N0217 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0214,N0215,N0216,True.intro⟩

theorem N0218 : CoverNode space [136, 80, 96, 192] 4 [(130, 0), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292061355432539394557191490463960446041950601184834248 (by decide +kernel)

theorem N0219 : CoverNode space [136, 80, 96, 192] 4 [(130, 1), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917512630988688195328222054601664560626663856757 (by decide +kernel)

theorem N0220 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1223219993160077977205233694719287904247551735103029 (by decide +kernel)

theorem N0221 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0218,N0219,N0220,True.intro⟩

theorem N0222 : CoverNode space [66, 130, 136, 80, 96, 192] 3 [(18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0210,N0213,N0217,N0221,True.intro⟩

end EFLOuterBoxes.S17
