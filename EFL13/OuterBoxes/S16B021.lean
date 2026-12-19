module
public import EFL13.OuterBoxes.S16B020
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0335 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0331,N0332,N0333,N0334,True.intro⟩

theorem N0336 : CoverNode space [130, 80, 144, 96, 160] 5 [(66, 5), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 616102819245829891512354066974987868999558373366327 (by decide +kernel)

theorem N0337 : CoverNode space [66, 130, 80, 144, 96, 160] 4 [(18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 4 [(18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0326,N0330,N0335,N0336,True.intro⟩

theorem N0338 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 3 [(129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 3 [(129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0277,N0290,N0306,N0321,N0337,True.intro⟩

theorem N0339 : CoverNode space [129, 18, 66, 130, 80, 144, 96, 160] 2 [(65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 2 [(65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0257,N0338,True.intro⟩

theorem N0340 : CoverNode space [65, 129, 18, 66, 130, 80, 144, 96, 160] 1 [(33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 65 1 [(33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0205,N0339,True.intro⟩

theorem N0341 : CoverNode space [33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 33 0 [(204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0117,N0340,True.intro⟩

theorem N0342 : CoverNode space [204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 204 0 [(52, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0341,True.intro⟩

theorem N0343 : CoverNode space [52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply node_split 52 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0342,True.intro⟩

theorem N0344 : CoverNode space [42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(25, 0), (7, 0)] := by
  apply node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0343,True.intro⟩

theorem N0345 : CoverNode space [25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [(7, 0)] := by
  apply node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0344,True.intro⟩

theorem N0346 : CoverNode space [7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] 0 [] := by
  apply node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0345,True.intro⟩

theorem all : CoverNode space space 0 [] := N0346

end EFLOuterBoxes.S16
