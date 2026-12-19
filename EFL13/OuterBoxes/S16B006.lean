module
public import EFL13.OuterBoxes.S16B005
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0095 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133673171083008345779185388211241430760939349881834566 (by decide +kernel)

theorem N0096 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0093,N0094,N0095,True.intro⟩

theorem N0097 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264567321683385998521130663328250148594730097629669891 (by decide +kernel)

theorem N0098 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 790965432427319645261964886611031450113281633074965 (by decide +kernel)

theorem N0099 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1689346058203730217065445958217062164634572741642443 (by decide +kernel)

theorem N0100 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0097,N0098,N0099,True.intro⟩

theorem N0101 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0096,N0100,True.intro⟩

theorem N0102 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41157037595173959594342032477337152412275423541901241919 (by decide +kernel)

theorem N0103 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243532766835348873168685495336874943737737507458282452 (by decide +kernel)

theorem N0104 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283891155567513626904151074264709325017961570922419146 (by decide +kernel)

theorem N0105 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0102,N0103,N0104,True.intro⟩

theorem N0106 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 222612103402435352341537478758604973296803722851097260 (by decide +kernel)

theorem N0107 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1438398392356938061308394731807851953612998341538311 (by decide +kernel)

theorem N0108 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1689346058051262884753175212380522105647559633364506 (by decide +kernel)

theorem N0109 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 2), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0106,N0107,N0108,True.intro⟩

theorem N0110 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 3), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158367175123911699148689136855567431582425020321680585 (by decide +kernel)

end EFLOuterBoxes.S16
