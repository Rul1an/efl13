module
public import EFL13.OuterBoxes.S20B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0047 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 203815784048616893528622026255523160508521654221197946 (by decide +kernel)

theorem N0048 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0045,N0046,N0047,True.intro⟩

theorem N0049 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21482000051671137353607478556842094434522050025383506567 (by decide +kernel)

theorem N0050 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282270652292014974061439046176987664946877094707842799 (by decide +kernel)

theorem N0051 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283727818614702565816701380576468475832192331096695586 (by decide +kernel)

theorem N0052 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0049,N0050,N0051,True.intro⟩

theorem N0053 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0038,N0044,N0048,N0052,True.intro⟩

theorem N0054 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 1 [(66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0034,N0053,True.intro⟩

theorem N0055 : CoverNode space [66, 130, 12, 132, 72, 136, 144, 160] 0 [(18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 0 [(18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0022,N0054,True.intro⟩

theorem N0056 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 613425163629113597124821311888059477166968304994354299097837 (by decide +kernel)

theorem N0057 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5521071106625331510683617956585416697870444202808448644281 (by decide +kernel)

theorem N0058 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3878198771179077659668672738800593924240706545476892402125 (by decide +kernel)

theorem N0059 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0056,N0057,N0058,True.intro⟩

theorem N0060 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5747688683772907909633449877728938770956992534228687003731 (by decide +kernel)

theorem N0061 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36690397194097850366020804506579772451959465330296301443 (by decide +kernel)

theorem N0062 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0060,N0061,True.intro⟩

end EFLOuterBoxes.S20
