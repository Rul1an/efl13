module
public import EFL13.OuterBoxes.S20B032
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0527 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728966229161271725595550109061419287833562429170572 (by decide +kernel)

theorem N0528 : CoverNode space [72, 136, 144, 160] 4 [(132, 1), (12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243217241489081322909965934879138466048760015139 (by decide +kernel)

theorem N0529 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230575320695351719670649707300367388999721742589 (by decide +kernel)

theorem N0530 : CoverNode space [72, 136, 144, 160] 4 [(132, 3), (12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230575321141598587316317405444619947191469231786 (by decide +kernel)

theorem N0531 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 2899738580112045185459228936288619798031978734454 (by decide +kernel)

theorem N0532 : CoverNode space [132, 72, 136, 144, 160] 4 [(12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(12, 4), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0527,N0528,N0529,N0530,N0531,True.intro⟩

theorem N0533 : CoverNode space [132, 72, 136, 144, 160] 5 [(12, 5), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 198095069075864683439692533002601089226855627928720 (by decide +kernel)

theorem N0534 : CoverNode space [12, 132, 72, 136, 144, 160] 4 [(130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 4 [(130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0511,N0516,N0521,N0526,N0532,N0533,True.intro⟩

theorem N0535 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 3 [(66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0481,N0505,N0534,True.intro⟩

theorem N0536 : CoverNode space [66, 130, 12, 132, 72, 136, 144, 160] 2 [(18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0409,N0453,N0535,True.intro⟩

theorem N0537 : CoverNode space [18, 66, 130, 12, 132, 72, 136, 144, 160] 1 [(33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0275,N0349,N0536,True.intro⟩

theorem N0538 : CoverNode space [33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 33 0 [(193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0130,N0537,True.intro⟩

theorem N0539 : CoverNode space [193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 193 0 [(116, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0538,True.intro⟩

theorem N0540 : CoverNode space [116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply node_split 116 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0539,True.intro⟩

theorem N0541 : CoverNode space [42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(25, 0), (7, 0)] := by
  apply node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0540,True.intro⟩

theorem N0542 : CoverNode space [25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(7, 0)] := by
  apply node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0541,True.intro⟩

end EFLOuterBoxes.S20
