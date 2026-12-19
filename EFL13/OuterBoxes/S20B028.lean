module
public import EFL13.OuterBoxes.S20B027
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0447 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731276751462486510091232766225404017502315287195074 (by decide +kernel)

theorem N0448 : CoverNode space [72, 136, 144, 160] 4 [(132, 1), (12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243217241566108154365606973792196808934404025932 (by decide +kernel)

theorem N0449 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10244215479812043295252445930691163132377998683795 (by decide +kernel)

theorem N0450 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6696537055069714950261080064835029361459831785447 (by decide +kernel)

theorem N0451 : CoverNode space [132, 72, 136, 144, 160] 4 [(12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(12, 4), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0447,N0448,N0449,N0450,True.intro⟩

theorem N0452 : CoverNode space [12, 132, 72, 136, 144, 160] 3 [(130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0433,N0437,N0441,N0446,N0451,True.intro⟩

theorem N0453 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 2 [(66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0428,N0452,True.intro⟩

theorem N0454 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22381445002757175477579179531572051600710527136215330467 (by decide +kernel)

theorem N0455 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282241478445854540194677650242117237390476317616355606 (by decide +kernel)

theorem N0456 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237065061401710770929608690374188880185481207812607373 (by decide +kernel)

theorem N0457 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243997352234887998200906837487382380515106643099773341 (by decide +kernel)

theorem N0458 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292195461719604744388096448579183266562084182688777032 (by decide +kernel)

theorem N0459 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 0), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0454,N0455,N0456,N0457,N0458,True.intro⟩

theorem N0460 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 1), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237048274689547043456986743790630438279297915411074754 (by decide +kernel)

theorem N0461 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 1), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1180767804265442777461821485838101718005469505444583 (by decide +kernel)

theorem N0462 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 3), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1264090050215591915369475519178043066783694841839455 (by decide +kernel)

end EFLOuterBoxes.S20
