module
public import EFL13.OuterBoxes.S17B009
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0159 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0157,N0158,True.intro⟩

theorem N0160 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45065995531967080532247034136540757182678285406861680414 (by decide +kernel)

theorem N0161 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282241478445854540105370844973477978079473446452576645 (by decide +kernel)

theorem N0162 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292194503815015932739681798188088158433810387439639431 (by decide +kernel)

theorem N0163 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0160,N0161,N0162,True.intro⟩

theorem N0164 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0156,N0159,N0163,True.intro⟩

theorem N0165 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 1 [(129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0142,N0152,N0164,True.intro⟩

theorem N0166 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5112623872577569509843953451872629224564581908543052138182 (by decide +kernel)

theorem N0167 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26650878399520147606279591059238740736015355830838963856 (by decide +kernel)

theorem N0168 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22865980936525588877160527554159785976142434278960402980 (by decide +kernel)

theorem N0169 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0166,N0167,N0168,True.intro⟩

theorem N0170 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24722958803137156219417122859306684630172017887510254589 (by decide +kernel)

theorem N0171 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 198682723998145450577830675042634651009436837032099817 (by decide +kernel)

theorem N0172 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0170,N0171,True.intro⟩

theorem N0173 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22550304590818000613360711643334344860729668862837968505 (by decide +kernel)

theorem N0174 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130690577750460650487825428968965149285531905857558429 (by decide +kernel)

end EFLOuterBoxes.S17
