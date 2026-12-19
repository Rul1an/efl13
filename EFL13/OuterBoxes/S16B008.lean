module
public import EFL13.OuterBoxes.S16B007
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0127 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41240723178688400309903359490294299693298366658214588900 (by decide +kernel)

theorem N0128 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0125,N0126,N0127,True.intro⟩

theorem N0129 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0121,N0124,N0128,True.intro⟩

theorem N0130 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8344739114706341842346699862112642819151772693733509722932 (by decide +kernel)

theorem N0131 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26061881991230755778585398739988149700407765756814619654 (by decide +kernel)

theorem N0132 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0130,N0131,True.intro⟩

theorem N0133 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40204250441540449524903841251382868566777772811201979282 (by decide +kernel)

theorem N0134 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255261976416314408417908858415174756793523606500012 (by decide +kernel)

theorem N0135 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0133,N0134,True.intro⟩

theorem N0136 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0132,N0135,True.intro⟩

theorem N0137 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3860499765287796722868508844330237484201992293540497606234 (by decide +kernel)

theorem N0138 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22675953098325246473763672896190094972948847992121865145 (by decide +kernel)

theorem N0139 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 38266551396213402033783826968144792052119272358600220717 (by decide +kernel)

theorem N0140 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0137,N0138,N0139,True.intro⟩

theorem N0141 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 43889505784625446493270470712089477247517156071158627357 (by decide +kernel)

theorem N0142 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 2), (129, 0), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135796834646278674553993326251823886850770598783469718 (by decide +kernel)

end EFLOuterBoxes.S16
