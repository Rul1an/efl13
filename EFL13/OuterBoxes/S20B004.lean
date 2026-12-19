module
public import EFL13.OuterBoxes.S20B003
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0063 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3633067891886559014353917896042231207706475547818454278687 (by decide +kernel)

theorem N0064 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 30184462743170060570137287359920421993461833073614829209 (by decide +kernel)

theorem N0065 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34131057553799706496101106277528344391376615303372694750 (by decide +kernel)

theorem N0066 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0063,N0064,N0065,True.intro⟩

theorem N0067 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0059,N0062,N0066,True.intro⟩

theorem N0068 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5119695551990194052231783035614485290353040780984969999566 (by decide +kernel)

theorem N0069 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 37575199667912733135845346734793778226780058183101303829 (by decide +kernel)

theorem N0070 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22949665055221095984129222421877283629267002968731627066 (by decide +kernel)

theorem N0071 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0068,N0069,N0070,True.intro⟩

theorem N0072 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26459374597221411238185099075599279521475242168527403843 (by decide +kernel)

theorem N0073 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200086123928065910740262088716471838569469131681988514 (by decide +kernel)

theorem N0074 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0072,N0073,True.intro⟩

theorem N0075 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22947797931573885325932232877187820204732599142110863793 (by decide +kernel)

theorem N0076 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158487802003705048809640334671247080737277445627143937 (by decide +kernel)

theorem N0077 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 201958920436684653857346376188624779924142547234463314 (by decide +kernel)

theorem N0078 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0075,N0076,N0077,True.intro⟩

end EFLOuterBoxes.S20
