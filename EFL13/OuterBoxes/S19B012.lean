module
public import EFL13.OuterBoxes.S19B011
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0191 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0189,N0190,True.intro⟩

theorem N0192 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292326282945247579938963113034523398709834732165164173 (by decide +kernel)

theorem N0193 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1031519199839691024954159625974738751671882354706918 (by decide +kernel)

theorem N0194 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0192,N0193,True.intro⟩

theorem N0195 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0188,N0191,N0194,True.intro⟩

theorem N0196 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36206020967683431393757958962788819566615726658378368755 (by decide +kernel)

theorem N0197 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 125469033841487199612722132332253204835903383190795499 (by decide +kernel)

theorem N0198 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135826008575777538883820933333865677705325716822922691 (by decide +kernel)

theorem N0199 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0196,N0197,N0198,True.intro⟩

theorem N0200 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 223892501259073649587470921783443118172187699643271202 (by decide +kernel)

theorem N0201 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1603583904253177244768695283456244259443574206747900 (by decide +kernel)

theorem N0202 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0200,N0201,True.intro⟩

theorem N0203 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271005679820924090503675858460423903102504705239181548 (by decide +kernel)

theorem N0204 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1268546006755362082007296193422520713527758202771934 (by decide +kernel)

theorem N0205 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1701015588281075225468796027444543741297378771278249 (by decide +kernel)

theorem N0206 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0203,N0204,N0205,True.intro⟩

end EFLOuterBoxes.S19
