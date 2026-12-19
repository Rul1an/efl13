module
public import EFL13.OuterBoxes.S17B007
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0127 : CoverNode space [66, 130, 136, 80, 96, 192] 3 [(18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0118,N0122,N0126,True.intro⟩

theorem N0128 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 2 [(129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 2 [(129, 2), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0095,N0105,N0114,N0127,True.intro⟩

theorem N0129 : CoverNode space [129, 18, 66, 130, 136, 80, 96, 192] 1 [(65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 1 [(65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0082,N0128,True.intro⟩

theorem N0130 : CoverNode space [65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 65 0 [(33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0045,N0129,True.intro⟩

theorem N0131 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 720752204106880174679303861230195453878095131506560610560193 (by decide +kernel)

theorem N0132 : CoverNode space [136, 80, 96, 192] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7593220359203566536202405388479433633986759006392103783343 (by decide +kernel)

theorem N0133 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6101521230450266701132558524502698961769423370075376111115 (by decide +kernel)

theorem N0134 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0131,N0132,N0133,True.intro⟩

theorem N0135 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6915187107270366113698706655993693739911610221037912185711 (by decide +kernel)

theorem N0136 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 29327074468856281976143494047964447432888436109303521254 (by decide +kernel)

theorem N0137 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0135,N0136,True.intro⟩

theorem N0138 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3811001475848242103657960264428459926694418231688608148798 (by decide +kernel)

theorem N0139 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47864411321208913385928233012612911114979054966079222334 (by decide +kernel)

theorem N0140 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22074186456408237840306237137884296858813345059892274502 (by decide +kernel)

theorem N0141 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0138,N0139,N0140,True.intro⟩

theorem N0142 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 0), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0134,N0137,N0141,True.intro⟩

end EFLOuterBoxes.S17
