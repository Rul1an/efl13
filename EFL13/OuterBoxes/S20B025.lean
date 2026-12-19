module
public import EFL13.OuterBoxes.S20B024
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0399 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1133134245368482697893042178633899292804628090969197 (by decide +kernel)

theorem N0400 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1330595019216080218506048328999203339386415564057551 (by decide +kernel)

theorem N0401 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1698085599834021747611248333568565905879502503774378 (by decide +kernel)

theorem N0402 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0398,N0399,N0400,N0401,True.intro⟩

theorem N0403 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288719794116263741041460900086917329476101623357114597 (by decide +kernel)

theorem N0404 : CoverNode space [72, 136, 144, 160] 4 [(132, 1), (12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1700954574332070674467328691694668618472491740287361 (by decide +kernel)

theorem N0405 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1698085599499913411324887281800191442109377827133928 (by decide +kernel)

theorem N0406 : CoverNode space [72, 136, 144, 160] 5 [(132, 5), (12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 840057292909804905687670472651506221754139321929689 (by decide +kernel)

theorem N0407 : CoverNode space [132, 72, 136, 144, 160] 4 [(12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(12, 4), (130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0403,N0404,N0405,N0406,True.intro⟩

theorem N0408 : CoverNode space [12, 132, 72, 136, 144, 160] 3 [(130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 3), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0389,N0393,N0397,N0402,N0407,True.intro⟩

theorem N0409 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 2 [(66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0368,N0384,N0408,True.intro⟩

theorem N0410 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22857286267034647049297543942878669431565888782789194510 (by decide +kernel)

theorem N0411 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 216922792730800546221391475756556547627279184960428601 (by decide +kernel)

theorem N0412 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 149915291367319460347694352150701549143438046522912649 (by decide +kernel)

theorem N0413 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 190967166823084442977986792190539740870966615166735222 (by decide +kernel)

theorem N0414 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 0), (66, 1), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0410,N0411,N0412,N0413,True.intro⟩

end EFLOuterBoxes.S20
