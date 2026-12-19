module
public import EFL13.OuterBoxes.S20B016
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0271 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 222767667459586731812819753571662495946710126696045 (by decide +kernel)

theorem N0272 : CoverNode space [132, 72, 136, 144, 160] 4 [(12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0268,N0269,N0270,N0271,True.intro⟩

theorem N0273 : CoverNode space [12, 132, 72, 136, 144, 160] 3 [(130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0254,N0258,N0262,N0267,N0272,True.intro⟩

theorem N0274 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 2 [(66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0230,N0249,N0273,True.intro⟩

theorem N0275 : CoverNode space [66, 130, 12, 132, 72, 136, 144, 160] 1 [(18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0176,N0211,N0274,True.intro⟩

theorem N0276 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6109063560489734483628071508460268010242985908416338132488 (by decide +kernel)

theorem N0277 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34008246690614579008408625277964908264763011898912162486 (by decide +kernel)

theorem N0278 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25258037315405657333282761630647342889057812442760858278 (by decide +kernel)

theorem N0279 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0276,N0277,N0278,True.intro⟩

theorem N0280 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 49373546259944091088819306163113296064425800996493616912 (by decide +kernel)

theorem N0281 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 222296707597797398545705508976708103516989096064426788 (by decide +kernel)

theorem N0282 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0280,N0281,True.intro⟩

theorem N0283 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45360379832883416881253878924088079792208016296384608724 (by decide +kernel)

theorem N0284 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 180308405817397020532286212552781352990496399140759321 (by decide +kernel)

theorem N0285 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132482977911121994055463006087444194088590137607590861 (by decide +kernel)

theorem N0286 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0283,N0284,N0285,True.intro⟩

end EFLOuterBoxes.S20
