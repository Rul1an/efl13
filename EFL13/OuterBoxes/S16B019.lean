module
public import EFL13.OuterBoxes.S16B018
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0303 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6342707182140761459152715104369199951705767552079 (by decide +kernel)

theorem N0304 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8337752501857125147857493923574705594460161482752 (by decide +kernel)

theorem N0305 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0302,N0303,N0304,True.intro⟩

theorem N0306 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0294,N0297,N0301,N0305,True.intro⟩

theorem N0307 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281746306145930513045614618817993222886805561699822595 (by decide +kernel)

theorem N0308 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 789257758146605129479203248253900342838734820742151 (by decide +kernel)

theorem N0309 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1409676995914624402005434894917080085948521037959293 (by decide +kernel)

theorem N0310 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700294687372593043013668840788962754495716559 (by decide +kernel)

theorem N0311 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0307,N0308,N0309,N0310,True.intro⟩

theorem N0312 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 897412359401543565611213333493619858027938137020842 (by decide +kernel)

theorem N0313 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4754624347189829814702262243927983056115081385452 (by decide +kernel)

theorem N0314 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005160073717909261937238324979664917754147347831 (by decide +kernel)

theorem N0315 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0312,N0313,N0314,True.intro⟩

theorem N0316 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1604382793201547682167803723001080048671860022462288 (by decide +kernel)

theorem N0317 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005160072592419443973089673323309893625946374462 (by decide +kernel)

theorem N0318 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230541786374772511746484701320280011145816637307 (by decide +kernel)

end EFLOuterBoxes.S16
