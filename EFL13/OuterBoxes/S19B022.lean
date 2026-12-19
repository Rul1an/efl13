module
public import EFL13.OuterBoxes.S19B021
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0351 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 1), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5521424065853166854229837549070638966843962717824 (by decide +kernel)

theorem N0352 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 1), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10242856067670380539448297707370305195437756296970 (by decide +kernel)

theorem N0353 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 1), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 1), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0350,N0351,N0352,True.intro⟩

theorem N0354 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 2), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1536922619641281092382560399499930664123815151524166 (by decide +kernel)

theorem N0355 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 2), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9383669657612447432399337147750935994673415048134 (by decide +kernel)

theorem N0356 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 2), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243578264995168975142264161646452278080506595570 (by decide +kernel)

theorem N0357 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 2), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 2), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0354,N0355,N0356,True.intro⟩

theorem N0358 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728966588554828958589264345410368687047164701247460 (by decide +kernel)

theorem N0359 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005193762478359429802428018624736035512058017826 (by decide +kernel)

theorem N0360 : CoverNode space [72, 136, 48, 144] 4 [(132, 2), (36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243578270830090191596576240228445733945714097145 (by decide +kernel)

theorem N0361 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4130681416900966365246953687349223614584475759580 (by decide +kernel)

theorem N0362 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0358,N0359,N0360,N0361,True.intro⟩

theorem N0363 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0349,N0353,N0357,N0362,True.intro⟩

theorem N0364 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 0), (12, 4), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292327878035967339548290316263715545347920465357874792 (by decide +kernel)

theorem N0365 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 0), (12, 4), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1729750756940964873948654210887110534467187474514644 (by decide +kernel)

theorem N0366 : CoverNode space [72, 136, 48, 144] 4 [(132, 2), (36, 0), (12, 4), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1729750757078760887934899339278563777424494864335260 (by decide +kernel)

end EFLOuterBoxes.S19
