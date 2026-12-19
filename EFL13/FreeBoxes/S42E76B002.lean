module
public import EFL13.FreeBoxes.S42E76B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S42E76
theorem N16 : EFLFreeBox.CoverNode 76 space [129, 130, 132, 136, 144, 96, 160, 192] 3 [(65, 3), (33, 2), (82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N13,N14,N15,True.intro⟩

theorem N17 : EFLFreeBox.CoverNode 76 space [65, 129, 130, 132, 136, 144, 96, 160, 192] 2 [(33, 2), (82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N12,N16,True.intro⟩

theorem N18 : EFLFreeBox.CoverNode 76 space [33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 1 [(82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(82, 0), (76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N10,N11,N17,True.intro⟩

theorem N19 : EFLFreeBox.CoverNode 76 space [82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 1 [(76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 82 1 [(76, 1), (52, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,True.intro⟩

theorem N20 : EFLFreeBox.CoverNode 76 space [76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 0 [(52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 76 0 [(52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N7,N19,True.intro⟩

theorem N21 : EFLFreeBox.CoverNode 76 space [52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 52 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N20,True.intro⟩

theorem N22 : EFLFreeBox.CoverNode 76 space [42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 76 space [25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 76 space [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,True.intro⟩

theorem all : EFLFreeBox.CoverNode 76 space space 0 [] := N24

end EFLBoxRuns.S42E76
