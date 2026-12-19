module
public import EFL13.OuterBoxes.S17B003
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0063 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0060,N0061,N0062,True.intro⟩

theorem N0064 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0059,N0063,True.intro⟩

theorem N0065 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44711537714245000875324389461037019188375875809967991468 (by decide +kernel)

theorem N0066 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264921058203586143352471447037500371340624479403381247 (by decide +kernel)

theorem N0067 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264910742294609168079756240130465967686672390782206705 (by decide +kernel)

theorem N0068 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 262144547535203210573349023851627661530826618376086336 (by decide +kernel)

theorem N0069 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0065,N0066,N0067,N0068,True.intro⟩

theorem N0070 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 287377810726781799213947388322597261944374622728537424 (by decide +kernel)

theorem N0071 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0069,N0070,True.intro⟩

theorem N0072 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0064,N0071,True.intro⟩

theorem N0073 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8110299190537706412344766285514631066882144992039439251538 (by decide +kernel)

theorem N0074 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22675829303777828296465352954510209334626603500619223573 (by decide +kernel)

theorem N0075 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22947921726599809109247318541651780175494645177198117342 (by decide +kernel)

theorem N0076 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0073,N0074,N0075,True.intro⟩

theorem N0077 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21793284375685004532155397847448904142631533759535545670 (by decide +kernel)

theorem N0078 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 282241478467391571514743988268524267787648074015043095 (by decide +kernel)

end EFLOuterBoxes.S17
