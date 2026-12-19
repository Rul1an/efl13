module
public import EFL13.FreeBoxes.S47E200B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S47E200
theorem N16 : EFLFreeBox.CoverNode 200 space [129, 18, 66, 130, 12, 48, 144, 96] 3 [(65, 3), (33, 2), (200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N14,N15,True.intro⟩

theorem N17 : EFLFreeBox.CoverNode 200 space [65, 129, 18, 66, 130, 12, 48, 144, 96] 2 [(33, 2), (200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N13,N16,True.intro⟩

theorem N18 : EFLFreeBox.CoverNode 200 space [33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(200, 1), (164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N9,N12,N17,True.intro⟩

theorem N19 : EFLFreeBox.CoverNode 200 space [200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 200 0 [(164, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N6,N18,True.intro⟩

theorem N20 : EFLFreeBox.CoverNode 200 space [164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 164 0 [(84, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N19,True.intro⟩

theorem N21 : EFLFreeBox.CoverNode 200 space [84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 84 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N20,True.intro⟩

theorem N22 : EFLFreeBox.CoverNode 200 space [42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 200 space [25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 200 space [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,True.intro⟩

theorem all : EFLFreeBox.CoverNode 200 space space 0 [] := N24

end EFLBoxRuns.S47E200
