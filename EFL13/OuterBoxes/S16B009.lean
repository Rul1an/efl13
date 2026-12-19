module
public import EFL13.OuterBoxes.S16B008
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0143 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0141,N0142,True.intro⟩

theorem N0144 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48873327735029238271836196391114894821041811237604331133 (by decide +kernel)

theorem N0145 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282241478445854540199913677296517138498231097374636358 (by decide +kernel)

theorem N0146 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292194503933076625674318911312810232224002090197281216 (by decide +kernel)

theorem N0147 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0144,N0145,N0146,True.intro⟩

theorem N0148 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0140,N0143,N0147,True.intro⟩

theorem N0149 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 1 [(129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0129,N0136,N0148,True.intro⟩

theorem N0150 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3768802764493970455065626171638490866711899024447581841851 (by decide +kernel)

theorem N0151 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24722958802478237649205677250209013781644219370907937008 (by decide +kernel)

theorem N0152 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22865980936533935395879380542357440431896761240609971885 (by decide +kernel)

theorem N0153 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0150,N0151,N0152,True.intro⟩

theorem N0154 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26187405239181805693946894085899335973301311753927799117 (by decide +kernel)

theorem N0155 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 201929122241239435470159710961599902103679729790272027 (by decide +kernel)

theorem N0156 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0154,N0155,True.intro⟩

theorem N0157 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22843317673400561553214962990277039578472285122643184843 (by decide +kernel)

theorem N0158 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268011830394981475590578383288793411694298736484230760 (by decide +kernel)

end EFLOuterBoxes.S16
