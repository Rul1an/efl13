module
public import EFL13.OuterBoxes.S20B030
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0495 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 2), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 2), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0492,N0493,N0494,True.intro⟩

theorem N0496 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 802719981473715808565624389774389268663557998422638 (by decide +kernel)

theorem N0497 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4755622889659177557504097845804165928483181910733 (by decide +kernel)

theorem N0498 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243217242814548403438649466290390180295182667830 (by decide +kernel)

theorem N0499 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0496,N0497,N0498,True.intro⟩

theorem N0500 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731276751677656775725970260906782314774884984715336 (by decide +kernel)

theorem N0501 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9944153044893380477076084464216211470578689449233 (by decide +kernel)

theorem N0502 : CoverNode space [72, 136, 144, 160] 4 [(132, 3), (12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243217241566108155236853077549958863687509802670 (by decide +kernel)

theorem N0503 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7656157308097882004019305600114540112108410336709 (by decide +kernel)

theorem N0504 : CoverNode space [132, 72, 136, 144, 160] 4 [(12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(12, 4), (130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0500,N0501,N0502,N0503,True.intro⟩

theorem N0505 : CoverNode space [12, 132, 72, 136, 144, 160] 3 [(130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 1), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0486,N0491,N0495,N0499,N0504,True.intro⟩

theorem N0506 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 0), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292194503875030483572951787897131439075161508558347572 (by decide +kernel)

theorem N0507 : CoverNode space [72, 136, 144, 160] 4 [(132, 1), (12, 0), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 803470526652410238831497299843623390078980788622256 (by decide +kernel)

theorem N0508 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 0), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961561389889657285032746268001999270136503367243 (by decide +kernel)

theorem N0509 : CoverNode space [72, 136, 144, 160] 4 [(132, 3), (12, 0), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961561720337650382385055942027131322157640426581 (by decide +kernel)

theorem N0510 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 0), (130, 4), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 624153634808382577152036906157165751344453494323519 (by decide +kernel)

end EFLOuterBoxes.S20
