module
public import EFL13.OuterBoxes.S20B021
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0351 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 43889505770762320502982329480919022558646121065762952016 (by decide +kernel)

theorem N0352 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41984115381083640194454830373705085534271458891882052330 (by decide +kernel)

theorem N0353 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 32273451192767865943493170055005428155014079587883067140 (by decide +kernel)

theorem N0354 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0350,N0351,N0352,N0353,True.intro⟩

theorem N0355 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45792884015220721244135995984050744552074306783661063383 (by decide +kernel)

theorem N0356 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285068840035254745720075916468454231344444149841892882 (by decide +kernel)

theorem N0357 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 191499687467273576073185846650460757679296395840657811 (by decide +kernel)

theorem N0358 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0355,N0356,N0357,True.intro⟩

theorem N0359 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22545476753728683047861931747559594907810685855039665744 (by decide +kernel)

theorem N0360 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 224089168388364356385541441144261302843166962254565752 (by decide +kernel)

theorem N0361 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 202206510918430743262199913544045850124446005802232850 (by decide +kernel)

theorem N0362 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0359,N0360,N0361,True.intro⟩

theorem N0363 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36193671904073703501939511444509744102868356377131286059 (by decide +kernel)

theorem N0364 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 191499687467273575871199694631179056687578849015785116 (by decide +kernel)

theorem N0365 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 247483951035842403845484279498309220661890679527003899 (by decide +kernel)

theorem N0366 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 287471634357680087252890899736094681975145714102611884 (by decide +kernel)

end EFLOuterBoxes.S20
