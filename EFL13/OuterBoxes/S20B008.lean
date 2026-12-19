module
public import EFL13.OuterBoxes.S20B007
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0127 : CoverNode space [12, 132, 72, 136, 144, 160] 3 [(130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0108,N0112,N0116,N0121,N0126,True.intro⟩

theorem N0128 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 2 [(66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0103,N0127,True.intro⟩

theorem N0129 : CoverNode space [66, 130, 12, 132, 72, 136, 144, 160] 1 [(18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0084,N0128,True.intro⟩

theorem N0130 : CoverNode space [18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [(33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 0 [(33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0055,N0129,True.intro⟩

theorem N0131 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1309842771854107907413931418759606942879129055989344785985520 (by decide +kernel)

theorem N0132 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5720582065429615863949396581352999679218431231347191750684 (by decide +kernel)

theorem N0133 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3860520686804694902493328754697654063109528188367331809760 (by decide +kernel)

theorem N0134 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0131,N0132,N0133,True.intro⟩

theorem N0135 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3625386538011547501473889370843328279765302195403186118388 (by decide +kernel)

theorem N0136 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48293035506835221414249898933338283384677284338810919907 (by decide +kernel)

theorem N0137 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0135,N0136,True.intro⟩

theorem N0138 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7743667784548925269175849925227622456637593472424511181846 (by decide +kernel)

theorem N0139 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 30187947934363273259767950004739609272232910639678460089 (by decide +kernel)

theorem N0140 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22933428668650228588721599445046148548147089481688098822 (by decide +kernel)

theorem N0141 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0138,N0139,N0140,True.intro⟩

theorem N0142 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0134,N0137,N0141,True.intro⟩

end EFLOuterBoxes.S20
