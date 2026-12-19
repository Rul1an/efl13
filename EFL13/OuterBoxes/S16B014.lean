module
public import EFL13.OuterBoxes.S16B013
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0223 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133796961990895408006561572494525152277357513767078748 (by decide +kernel)

theorem N0224 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0221,N0222,N0223,True.intro⟩

theorem N0225 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 219507431212495337847727838080699649383773504546047842 (by decide +kernel)

theorem N0226 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 802009136532050235145715102495279927144899629239841 (by decide +kernel)

theorem N0227 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690872052130649711279938459846446700005489270774011 (by decide +kernel)

theorem N0228 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0225,N0226,N0227,True.intro⟩

theorem N0229 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0224,N0228,True.intro⟩

theorem N0230 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 43763981071639972278940892236400108430815628813153372686 (by decide +kernel)

theorem N0231 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 236512472945431563675683961806075940447611657810607069 (by decide +kernel)

theorem N0232 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 226429298204570730580602150638402100925074676787939344 (by decide +kernel)

theorem N0233 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0230,N0231,N0232,True.intro⟩

theorem N0234 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 131946443732054782588977603201542999513702854708435432 (by decide +kernel)

theorem N0235 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1532735720024524492142041049990504359599346537706919 (by decide +kernel)

theorem N0236 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0234,N0235,True.intro⟩

theorem N0237 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 223107284342205325715198045679016542671751525870493755 (by decide +kernel)

theorem N0238 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 897412410696401772609891723177579230149405659995814 (by decide +kernel)

end EFLOuterBoxes.S16
