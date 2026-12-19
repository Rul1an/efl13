module
public import EFL13.OuterBoxes.S19B014
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0239 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22384919205570138131491676051714893099011586866466360569 (by decide +kernel)

theorem N0240 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 203098615093105208440176664307644175393822550602445214 (by decide +kernel)

theorem N0241 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 267640678787944932584197151014298980779775723764297245 (by decide +kernel)

theorem N0242 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292556527690090988318391952414870385641690428900883065 (by decide +kernel)

theorem N0243 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0239,N0240,N0241,N0242,True.intro⟩

theorem N0244 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0230,N0234,N0238,N0243,True.intro⟩

theorem N0245 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36532385078806342937837292899760051075939969790460045355 (by decide +kernel)

theorem N0246 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238768778032454237351324377782766168900295659680069917 (by decide +kernel)

theorem N0247 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158438725212591150631172989733164365527125312852972723 (by decide +kernel)

theorem N0248 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0245,N0246,N0247,True.intro⟩

theorem N0249 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 177010464676293754780082203982882761977849812959282592 (by decide +kernel)

theorem N0250 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1717656417261030235529015546629068089019377742260534 (by decide +kernel)

theorem N0251 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0249,N0250,True.intro⟩

theorem N0252 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158333125127069948590600019266454252657977126877028578 (by decide +kernel)

theorem N0253 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 3), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 897032868816194508259785422469523005199736151554873 (by decide +kernel)

theorem N0254 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690877745660508148681172610603937722784934387497767 (by decide +kernel)

end EFLOuterBoxes.S19
