module
public import EFL13.FreeBoxes.S47E25B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S47E25
theorem N21 : EFLFreeBox.CoverNode 25 space [129, 18, 66, 130, 12, 48, 144, 96] 3 [(65, 3), (33, 2), (200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N19,N20,True.intro⟩

theorem N22 : EFLFreeBox.CoverNode 25 space [65, 129, 18, 66, 130, 12, 48, 144, 96] 2 [(33, 2), (200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 25 space [33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(200, 0), (164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N15,N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 25 space [200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 200 1 [(164, 0), (84, 0), (42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,True.intro⟩

theorem N25 : EFLFreeBox.CoverNode 25 space [164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(84, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 164 1 [(84, 0), (42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N24,True.intro⟩

theorem N26 : EFLFreeBox.CoverNode 25 space [84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 84 1 [(42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N25,True.intro⟩

theorem N27 : EFLFreeBox.CoverNode 25 space [42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 1 [(25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 42 1 [(25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N26,True.intro⟩

theorem N28 : EFLFreeBox.CoverNode 25 space [25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N10,N27,True.intro⟩

theorem N29 : EFLFreeBox.CoverNode 25 space [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N28,True.intro⟩

theorem all : EFLFreeBox.CoverNode 25 space space 0 [] := N29

end EFLBoxRuns.S47E25
