module
public import EFL13.OuterBoxes.S17B022
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0367 : CoverNode space [66, 130, 136, 80, 96, 192] 4 [(18, 4), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 4 [(18, 4), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0356,N0360,N0365,N0366,True.intro⟩

theorem N0368 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 3 [(129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 3 [(129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0307,N0320,N0336,N0351,N0367,True.intro⟩

theorem N0369 : CoverNode space [129, 18, 66, 130, 136, 80, 96, 192] 2 [(65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 2 [(65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0287,N0368,True.intro⟩

theorem N0370 : CoverNode space [65, 129, 18, 66, 130, 136, 80, 96, 192] 1 [(33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 65 1 [(33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0224,N0369,True.intro⟩

theorem N0371 : CoverNode space [33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 33 0 [(180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0130,N0370,True.intro⟩

theorem N0372 : CoverNode space [180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 180 0 [(76, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0371,True.intro⟩

theorem N0373 : CoverNode space [76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply node_split 76 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0372,True.intro⟩

theorem N0374 : CoverNode space [42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(25, 0), (7, 0)] := by
  apply node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0373,True.intro⟩

theorem N0375 : CoverNode space [25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [(7, 0)] := by
  apply node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0374,True.intro⟩

theorem N0376 : CoverNode space [7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] 0 [] := by
  apply node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0375,True.intro⟩

theorem all : CoverNode space space 0 [] := N0376

end EFLOuterBoxes.S17
