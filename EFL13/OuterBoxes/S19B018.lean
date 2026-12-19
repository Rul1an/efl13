module
public import EFL13.OuterBoxes.S19B017
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0287 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 3), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 3), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0273,N0277,N0281,N0286,True.intro⟩

theorem N0288 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 2 [(130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0244,N0256,N0268,N0287,True.intro⟩

theorem N0289 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25585896443416857653520726169255831256654039593964996196 (by decide +kernel)

theorem N0290 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238440800038057280745144310636018402772198818514441391 (by decide +kernel)

theorem N0291 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132038793903666057010700442958628150042568533149056131 (by decide +kernel)

theorem N0292 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 180896227319428906667527008454365695521110112576313626 (by decide +kernel)

theorem N0293 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0289,N0290,N0291,N0292,True.intro⟩

theorem N0294 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 1), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 128855697571563533978944167083347772907255743495501380 (by decide +kernel)

theorem N0295 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 1), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 781294997534668255700005933903915828767857869824289 (by decide +kernel)

theorem N0296 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 1), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1555929776670846821191663086187493421112716615583056 (by decide +kernel)

theorem N0297 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 1), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 1), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0294,N0295,N0296,True.intro⟩

theorem N0298 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 2), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132038793903666057052369948864886793209243211462022477 (by decide +kernel)

theorem N0299 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 2), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1675688715676387384673548187802631458899644757581314 (by decide +kernel)

theorem N0300 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 2), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731103713662007215613472400565244412523150038311130 (by decide +kernel)

theorem N0301 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 2), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 2), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0298,N0299,N0300,True.intro⟩

theorem N0302 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 236642110940001005637792846487912108714158149891404975 (by decide +kernel)

end EFLOuterBoxes.S19
