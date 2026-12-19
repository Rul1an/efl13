module
public import EFL13.OuterBoxes.S20B019
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0319 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1180767804265442776859496819160720798934376769161251 (by decide +kernel)

theorem N0320 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 748285654953638481958947502950925814616000358632638 (by decide +kernel)

theorem N0321 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690877745807622142616605313353589652618737943904059 (by decide +kernel)

theorem N0322 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0318,N0319,N0320,N0321,True.intro⟩

theorem N0323 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0309,N0313,N0317,N0322,True.intro⟩

theorem N0324 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255079964309371423580744904258767311753445352409902 (by decide +kernel)

theorem N0325 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 752910622098878983713532642317089877412614919870538 (by decide +kernel)

theorem N0326 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728094658055705371165977684000853338261209486910834 (by decide +kernel)

theorem N0327 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680561863744690444004772344574523708181702694310538 (by decide +kernel)

theorem N0328 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 0), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0324,N0325,N0326,N0327,True.intro⟩

theorem N0329 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 1), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 752989716001159430419438860960381046937799942376459 (by decide +kernel)

theorem N0330 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 1), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10242774879483692923890744756515689780415173030607 (by decide +kernel)

theorem N0331 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 1), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9944153038931149077864710119430841403312421195588 (by decide +kernel)

theorem N0332 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 1), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 1), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0329,N0330,N0331,True.intro⟩

theorem N0333 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 2), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1132796172022674534935884490436690287273117847241132 (by decide +kernel)

theorem N0334 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 2), (130, 3), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7136266093880419608353999666076678841330262713515 (by decide +kernel)

end EFLOuterBoxes.S20
