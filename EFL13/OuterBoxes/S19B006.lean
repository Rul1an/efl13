module
public import EFL13.OuterBoxes.S19B005
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0095 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0092,N0093,N0094,True.intro⟩

theorem N0096 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0084,N0087,N0091,N0095,True.intro⟩

theorem N0097 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24630436457931987386954011239005215085095557719066431901 (by decide +kernel)

theorem N0098 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 193492672840976026450545382161584113098308044480013292 (by decide +kernel)

theorem N0099 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0097,N0098,True.intro⟩

theorem N0100 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268002307962449452432854749952067824137958741594117141 (by decide +kernel)

theorem N0101 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 781237318486150184032470515416109393408311161916056 (by decide +kernel)

theorem N0102 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0100,N0101,True.intro⟩

theorem N0103 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 283211963365183505016116568743121424769704354581319642 (by decide +kernel)

theorem N0104 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071806181053618480220968071898734943784652374743346 (by decide +kernel)

theorem N0105 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0103,N0104,True.intro⟩

theorem N0106 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 1), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0099,N0102,N0105,True.intro⟩

theorem N0107 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40361939548201764271576842159345130630583774888920383836 (by decide +kernel)

theorem N0108 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248558271797518188944786790202429334341362982702901430 (by decide +kernel)

theorem N0109 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248351943700950236441645152311616805759149500040146375 (by decide +kernel)

theorem N0110 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0107,N0108,N0109,True.intro⟩

end EFLOuterBoxes.S19
