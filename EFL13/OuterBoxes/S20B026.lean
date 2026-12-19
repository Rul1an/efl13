module
public import EFL13.OuterBoxes.S20B025
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0415 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 226438820550851485638341378346336700972658118117790860 (by decide +kernel)

theorem N0416 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1686614753733983498824585627380848019009211993784105 (by decide +kernel)

theorem N0417 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1129983235639552916114742793427995966433783040329819 (by decide +kernel)

theorem N0418 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0415,N0416,N0417,True.intro⟩

theorem N0419 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 170511400826475453058418399898371884643293671192351574 (by decide +kernel)

theorem N0420 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1129983285791744741657731718672399942346656153095635 (by decide +kernel)

theorem N0421 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1132795556505924318950858965678550085725423887854479 (by decide +kernel)

theorem N0422 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0419,N0420,N0421,True.intro⟩

theorem N0423 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130481085426753750414257928447057144475577107076462267 (by decide +kernel)

theorem N0424 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1264090050215591915994556173548448219531812026374394 (by decide +kernel)

theorem N0425 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 803700268835651208875440072006094491344426517742393 (by decide +kernel)

theorem N0426 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731164727414543429524683206518297356566050982490336 (by decide +kernel)

theorem N0427 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0423,N0424,N0425,N0426,True.intro⟩

theorem N0428 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0414,N0418,N0422,N0427,True.intro⟩

theorem N0429 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 0), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135796652607200486237376135413188326611287290408360254 (by decide +kernel)

theorem N0430 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 0), (130, 3), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 803531565954311682990574848529811872256226282286270 (by decide +kernel)

end EFLOuterBoxes.S20
