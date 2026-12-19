module
public import EFL13.OuterBoxes.S19B006
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0111 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 168971033845744407259312531498435853359600435584782537 (by decide +kernel)

theorem N0112 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1666334374230802695539276615019263469933527557223262 (by decide +kernel)

theorem N0113 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0111,N0112,True.intro⟩

theorem N0114 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248351943701113664507177865069560245158669641434129595 (by decide +kernel)

theorem N0115 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1729581720823806819827108718012193588282127896177730 (by decide +kernel)

theorem N0116 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690760720168161693153967084317452256609135499897501 (by decide +kernel)

theorem N0117 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0114,N0115,N0116,True.intro⟩

theorem N0118 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0110,N0113,N0117,True.intro⟩

theorem N0119 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45293179691411787795831801734636675678125270687517180542 (by decide +kernel)

theorem N0120 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243197242807865845044894352205413815471252517455640995 (by decide +kernel)

theorem N0121 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283872119480577461317786851393594383362889257361151707 (by decide +kernel)

theorem N0122 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0119,N0120,N0121,True.intro⟩

theorem N0123 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 1), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290193270387414987730873001121682927607612098675539677 (by decide +kernel)

theorem N0124 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 1), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071806181381595269861618846600728688780981962552016 (by decide +kernel)

theorem N0125 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 1), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 1), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0123,N0124,True.intro⟩

theorem N0126 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 2), (12, 3), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248351943701113664433475788081476010397272420405668723 (by decide +kernel)

end EFLOuterBoxes.S19
