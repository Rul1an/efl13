module
public import EFL13.OuterBoxes.S16B010
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0175 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0168,N0171,N0174,True.intro⟩

theorem N0176 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22550428385339772259434094413987344971225686039240450926 (by decide +kernel)

theorem N0177 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 236549760588864012748590765434278517616819488933119876 (by decide +kernel)

theorem N0178 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 244027947800765377893042999395346785494305274850734959 (by decide +kernel)

theorem N0179 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0176,N0177,N0178,True.intro⟩

theorem N0180 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248710638505518217404040373007718423042578550878076053 (by decide +kernel)

theorem N0181 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1144994227229299394092148171127760044035824613514726 (by decide +kernel)

theorem N0182 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0180,N0181,True.intro⟩

theorem N0183 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 153211737467895316860238595774620260503057200349624643 (by decide +kernel)

theorem N0184 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 789990274371451815029898485197345068403462734054579 (by decide +kernel)

theorem N0185 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961562224184150273859893773911713481873829019336 (by decide +kernel)

theorem N0186 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0183,N0184,N0185,True.intro⟩

theorem N0187 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0179,N0182,N0186,True.intro⟩

theorem N0188 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41967775014203373580761061811243431505462950931623699506 (by decide +kernel)

theorem N0189 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243532766833376063074372492883308925852236973453995263 (by decide +kernel)

theorem N0190 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290328282656564637162181128767380016210194951979466715 (by decide +kernel)

end EFLOuterBoxes.S16
