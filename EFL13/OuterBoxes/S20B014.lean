module
public import EFL13.OuterBoxes.S20B013
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0223 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259491669092540938104678035495402296179902159105186499 (by decide +kernel)

theorem N0224 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0221,N0222,N0223,True.intro⟩

theorem N0225 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22925143457746652146224048131294585576540701614554852737 (by decide +kernel)

theorem N0226 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 199540236543317483867746572154082574401298807043424967 (by decide +kernel)

theorem N0227 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259493134073697569077409736464638365150210537423104132 (by decide +kernel)

theorem N0228 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285738561789957138476798656207812278875210128464561103 (by decide +kernel)

theorem N0229 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0225,N0226,N0227,N0228,True.intro⟩

theorem N0230 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0216,N0220,N0224,N0229,True.intro⟩

theorem N0231 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 29436237535107765951073842773346674815427431876376254395 (by decide +kernel)

theorem N0232 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 153402184906896012964730554254330285988798571064718101 (by decide +kernel)

theorem N0233 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255262004195943738265171858649098140505057562896473 (by decide +kernel)

theorem N0234 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0231,N0232,N0233,True.intro⟩

theorem N0235 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 170838941161614145086123391698228021015923226331359404 (by decide +kernel)

theorem N0236 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1181534250004489357160861623375880019036743866028009 (by decide +kernel)

theorem N0237 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1180711458836198129255666491081588480689531906908500 (by decide +kernel)

theorem N0238 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0235,N0236,N0237,True.intro⟩

end EFLOuterBoxes.S20
