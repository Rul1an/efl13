module
public import EFL13.FreeBoxes.S45E7B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S45E7
theorem N20 : EFLFreeBox.CoverNode 7 space [129, 66, 20, 36, 132, 136, 160, 192] 3 [(65, 3), (33, 2), (146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,N19,True.intro⟩

theorem N21 : EFLFreeBox.CoverNode 7 space [65, 129, 66, 20, 36, 132, 136, 160, 192] 2 [(33, 2), (146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N17,N20,True.intro⟩

theorem N22 : EFLFreeBox.CoverNode 7 space [33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 33 1 [(146, 0), (112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N16,N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 7 space [146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 146 1 [(112, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 7 space [112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 112 1 [(76, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,True.intro⟩

theorem N25 : EFLFreeBox.CoverNode 7 space [76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 76 1 [(42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N24,True.intro⟩

theorem N26 : EFLFreeBox.CoverNode 7 space [42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 42 1 [(25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N25,True.intro⟩

theorem N27 : EFLFreeBox.CoverNode 7 space [25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(7, 1)] := by
  apply EFLFreeBox.node_split 25 1 [(7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N26,True.intro⟩

theorem N28 : EFLFreeBox.CoverNode 7 space [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N13,N27,True.intro⟩

theorem all : EFLFreeBox.CoverNode 7 space space 0 [] := N28

end EFLBoxRuns.S45E7
