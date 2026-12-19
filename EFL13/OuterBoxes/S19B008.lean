module
public import EFL13.OuterBoxes.S19B007
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0127 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 2), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 897051231735383579393769330373699541060902119951828 (by decide +kernel)

theorem N0128 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 2), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690760719510629233585128086130099790403051507908626 (by decide +kernel)

theorem N0129 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 2), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 2), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0126,N0127,N0128,True.intro⟩

theorem N0130 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 284005432722998432374284991043109033148507543313335081 (by decide +kernel)

theorem N0131 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 4), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071806182163297128377120334621097039172249802974496 (by decide +kernel)

theorem N0132 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 853568872685571046031319133457326714463456914843224 (by decide +kernel)

theorem N0133 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0130,N0131,N0132,True.intro⟩

theorem N0134 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0122,N0125,N0129,N0133,True.intro⟩

theorem N0135 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 2 [(130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0096,N0106,N0118,N0134,True.intro⟩

theorem N0136 : CoverNode space [130, 12, 36, 132, 72, 136, 48, 144] 1 [(66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0080,N0135,True.intro⟩

theorem N0137 : CoverNode space [66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 0 [(18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0046,N0136,True.intro⟩

theorem N0138 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 870406434170740402988712324803963617645059952769025577709122 (by decide +kernel)

theorem N0139 : CoverNode space [72, 136, 48, 144] 1 [(132, 1), (36, 0), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4174053470179043322675313735121714334728074632008498100950 (by decide +kernel)

theorem N0140 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7654692323466013330269388131357212096414791282988830563459 (by decide +kernel)

theorem N0141 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0138,N0139,N0140,True.intro⟩

theorem N0142 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 1), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3779108231588841976269692457328693042670841160592177848406 (by decide +kernel)

end EFLOuterBoxes.S19
