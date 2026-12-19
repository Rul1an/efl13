module
public import EFL13.OuterBoxes.S19B009
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0159 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22954595449306404065166923701163836244622337937233867019 (by decide +kernel)

theorem N0160 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0157,N0158,N0159,True.intro⟩

theorem N0161 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47651356896408686311053990787001872997314741037804100223 (by decide +kernel)

theorem N0162 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271005679818786954365910569977288316712411345580793474 (by decide +kernel)

theorem N0163 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0161,N0162,True.intro⟩

theorem N0164 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47864307312635301063663160376226969520916945984231818118 (by decide +kernel)

theorem N0165 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 215216592486049522389342659744601789620027155429548650 (by decide +kernel)

theorem N0166 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 287471634419501713109062719133839549366723312027281184 (by decide +kernel)

theorem N0167 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0164,N0165,N0166,True.intro⟩

theorem N0168 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0160,N0163,N0167,True.intro⟩

theorem N0169 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 1 [(130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0149,N0156,N0168,True.intro⟩

theorem N0170 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3760093083826879305662182059571741436707129783551805117855 (by decide +kernel)

theorem N0171 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24701667504226189785450882551729699023292318469674580551 (by decide +kernel)

theorem N0172 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36230902945243569794857452654307338105226718124265367268 (by decide +kernel)

theorem N0173 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0170,N0171,N0172,True.intro⟩

theorem N0174 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24696789121251409010545238531423353560291208992038786416 (by decide +kernel)

end EFLOuterBoxes.S19
