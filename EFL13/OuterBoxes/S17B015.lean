module
public import EFL13.OuterBoxes.S17B014
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0239 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264691112591273060744634712996266454036859849584713986 (by decide +kernel)

theorem N0240 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 289192640691023596960318726035665736728388371086029623 (by decide +kernel)

theorem N0241 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271140691830964676638294692773586540148184317434572449 (by decide +kernel)

theorem N0242 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0238,N0239,N0240,N0241,True.intro⟩

theorem N0243 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0229,N0237,N0242,True.intro⟩

theorem N0244 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28839111248808133913411889692161556290830471948992865288 (by decide +kernel)

theorem N0245 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 215220558140934135028421955849401536895634339429349362 (by decide +kernel)

theorem N0246 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135167564553781779251493870568676853097127674421154462 (by decide +kernel)

theorem N0247 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0244,N0245,N0246,True.intro⟩

theorem N0248 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 219507431212495337949901681747001666234873395294734773 (by decide +kernel)

theorem N0249 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1576500167052497920081045957400119854146662528215943 (by decide +kernel)

theorem N0250 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690872050978886101275601396215275957891848802316000 (by decide +kernel)

theorem N0251 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0248,N0249,N0250,True.intro⟩

theorem N0252 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 1), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0247,N0251,True.intro⟩

theorem N0253 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48216701198683590780499563235529421540695137842237196183 (by decide +kernel)

theorem N0254 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 145905707369745983626850554103898771021355714308158587 (by decide +kernel)

end EFLOuterBoxes.S17
