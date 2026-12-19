module
public import EFL13.OuterBoxes.S20B018
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0303 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 2), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0291,N0294,N0298,N0302,True.intro⟩

theorem N0304 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 1 [(66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0287,N0303,True.intro⟩

theorem N0305 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 28715195789557948631068263356474528013551123359359896802 (by decide +kernel)

theorem N0306 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 261033618043067669612425955674649210764006280709502265 (by decide +kernel)

theorem N0307 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158456920399915337514153833595553270530628506614112382 (by decide +kernel)

theorem N0308 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158038785357146108645169651758504489486395310736631330 (by decide +kernel)

theorem N0309 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0305,N0306,N0307,N0308,True.intro⟩

theorem N0310 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283179495442047469291034876368061698843122171943933033 (by decide +kernel)

theorem N0311 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1134378229235527512665414253588997403772515897290604 (by decide +kernel)

theorem N0312 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1180767804265442776823996013211284900301310027532948 (by decide +kernel)

theorem N0313 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0310,N0311,N0312,True.intro⟩

theorem N0314 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133833586515320749580293471020460871149223400072858163 (by decide +kernel)

theorem N0315 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1066913669535257253023612007353953714654948573062827 (by decide +kernel)

theorem N0316 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 937807083411759280787334592030747293128675311364384 (by decide +kernel)

theorem N0317 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0314,N0315,N0316,True.intro⟩

theorem N0318 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 0), (66, 2), (18, 1), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271005679733513427894939031670973134504357923126497817 (by decide +kernel)

end EFLOuterBoxes.S20
