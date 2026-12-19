module
public import EFL13.OuterBoxes.S17B018
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0303 : CoverNode space [136, 80, 96, 192] 4 [(130, 1), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690810547625253541265375029925112810372902166195267 (by decide +kernel)

theorem N0304 : CoverNode space [136, 80, 96, 192] 4 [(130, 2), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700202608275294271881661719790327131018861104 (by decide +kernel)

theorem N0305 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1168414504220681190861558653905098033681369217164603 (by decide +kernel)

theorem N0306 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0302,N0303,N0304,N0305,True.intro⟩

theorem N0307 : CoverNode space [66, 130, 136, 80, 96, 192] 3 [(18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 0), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0292,N0296,N0301,N0306,True.intro⟩

theorem N0308 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255253335656737295443014600758000373093464663329455 (by decide +kernel)

theorem N0309 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1716816595949539230428380682729779882149844765970381 (by decide +kernel)

theorem N0310 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680561813142204960756854464661998544273592233325531 (by decide +kernel)

theorem N0311 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0308,N0309,N0310,True.intro⟩

theorem N0312 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1576500141405966662278802742841851044716695677899878 (by decide +kernel)

theorem N0313 : CoverNode space [136, 80, 96, 192] 3 [(130, 2), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5309993758926315724341019309902348883883749392417 (by decide +kernel)

theorem N0314 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005160072814627258610061937588553010207934002542 (by decide +kernel)

theorem N0315 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0312,N0313,N0314,True.intro⟩

theorem N0316 : CoverNode space [136, 80, 96, 192] 4 [(130, 0), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 937816365923082621438020978282221267176955905270130 (by decide +kernel)

theorem N0317 : CoverNode space [136, 80, 96, 192] 4 [(130, 2), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6342707180114244809039404087805422233306876199205 (by decide +kernel)

theorem N0318 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6914028709638692243470342234345444226918146465493 (by decide +kernel)

end EFLOuterBoxes.S17
