module
public import EFL13.OuterBoxes.S20B012
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0207 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1717119943120724358057459339947144621601146851988202 (by decide +kernel)

theorem N0208 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071806181706160843896572626423826843628034116946253 (by decide +kernel)

theorem N0209 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0206,N0207,N0208,True.intro⟩

theorem N0210 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0195,N0201,N0205,N0209,True.intro⟩

theorem N0211 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 1 [(66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0188,N0210,True.intro⟩

theorem N0212 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4875127679094017627744874623124115772438459857540221380565 (by decide +kernel)

theorem N0213 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28715185558017762315205178147951867335556957732806336783 (by decide +kernel)

theorem N0214 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22843317673400561553214962983191251158797373315364536159 (by decide +kernel)

theorem N0215 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 33723909257625311147269332978519703136430528634574868902 (by decide +kernel)

theorem N0216 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0212,N0213,N0214,N0215,True.intro⟩

theorem N0217 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21143143318866347761533595015026859103924670647470657856 (by decide +kernel)

theorem N0218 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 192556671346273225590900335490219662788699042447031988 (by decide +kernel)

theorem N0219 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 199540236543317483841789066825778800001776509737725428 (by decide +kernel)

theorem N0220 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0217,N0218,N0219,True.intro⟩

theorem N0221 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21959698179043310210657311684029357176418943588741765070 (by decide +kernel)

theorem N0222 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 170642408145062667408940501449785156715703790167201068 (by decide +kernel)

end EFLOuterBoxes.S20
