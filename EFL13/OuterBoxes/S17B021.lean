module
public import EFL13.OuterBoxes.S17B020
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0335 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0332,N0333,N0334,True.intro⟩

theorem N0336 : CoverNode space [66, 130, 136, 80, 96, 192] 3 [(18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0324,N0327,N0331,N0335,True.intro⟩

theorem N0337 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281746306145930512770542433188528452200667106845813557 (by decide +kernel)

theorem N0338 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1566030175852167099396558670030353389086439641000865 (by decide +kernel)

theorem N0339 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 762558000870547222139490867155952213729033248689702 (by decide +kernel)

theorem N0340 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700794068179032892398821278834747377165755397 (by decide +kernel)

theorem N0341 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0337,N0338,N0339,N0340,True.intro⟩

theorem N0342 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1701192601322511671056026965606472828580706595259444 (by decide +kernel)

theorem N0343 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5479527952853682418872564687580890984162876001347 (by decide +kernel)

theorem N0344 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005157936052922145157726735641177502128380680347 (by decide +kernel)

theorem N0345 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0342,N0343,N0344,True.intro⟩

theorem N0346 : CoverNode space [136, 80, 96, 192] 4 [(130, 0), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1604382792572137236502416313113399316161945632652757 (by decide +kernel)

theorem N0347 : CoverNode space [136, 80, 96, 192] 4 [(130, 1), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005157917945734214361973586838170888100283201638 (by decide +kernel)

theorem N0348 : CoverNode space [136, 80, 96, 192] 4 [(130, 2), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230541785979842647292357118264009401721510408814 (by decide +kernel)

theorem N0349 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5898836261317381338842434406105302489931443162098 (by decide +kernel)

theorem N0350 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0346,N0347,N0348,N0349,True.intro⟩

end EFLOuterBoxes.S17
