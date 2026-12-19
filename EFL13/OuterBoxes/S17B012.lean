module
public import EFL13.OuterBoxes.S17B011
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0191 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 1), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0184,N0187,N0190,True.intro⟩

theorem N0192 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36103675919824063320310997119465168406863955439000589770 (by decide +kernel)

theorem N0193 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 157696651551503702949394241038816541610029882228372067 (by decide +kernel)

theorem N0194 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 266662695506719574475971922256799571649341186373938265 (by decide +kernel)

theorem N0195 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0192,N0193,N0194,True.intro⟩

theorem N0196 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 191358134718627056228367068164788643891608053291577131 (by decide +kernel)

theorem N0197 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 597255984431987987706087086092494361320857999950057 (by decide +kernel)

theorem N0198 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1059882733042080732227396350700703463090328123997564 (by decide +kernel)

theorem N0199 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0196,N0197,N0198,True.intro⟩

theorem N0200 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 752989716001090355820479487777330240000700303779536 (by decide +kernel)

theorem N0201 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0199,N0200,True.intro⟩

theorem N0202 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130616487907741052267585510623784106236936120681219744 (by decide +kernel)

theorem N0203 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1566030098912573455899725760910999849243259843344661 (by decide +kernel)

theorem N0204 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961561075532815602376326664101635941123036688472 (by decide +kernel)

theorem N0205 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0202,N0203,N0204,True.intro⟩

theorem N0206 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0195,N0201,N0205,True.intro⟩

end EFLOuterBoxes.S17
