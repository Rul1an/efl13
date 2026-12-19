module
public import EFL13.HighBoxes.S43E7B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLHighBoxRuns.S43E7
theorem N22 : EFLFreeBox.CoverNode 7 space [129, 66, 132, 136, 80, 96, 160, 192] 3 [(65, 3), (33, 2), (146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N20,N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 7 space [65, 129, 66, 132, 136, 80, 96, 160, 192] 2 [(33, 2), (146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N19,N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 7 space [33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 33 1 [(146, 0), (76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N16,N23,True.intro⟩

theorem N25 : EFLFreeBox.CoverNode 7 space [146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 146 1 [(76, 0), (52, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N24,True.intro⟩

theorem N26 : EFLFreeBox.CoverNode 7 space [76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(52, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 76 1 [(52, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N25,True.intro⟩

theorem N27 : EFLFreeBox.CoverNode 7 space [52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 52 1 [(42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N26,True.intro⟩

theorem N28 : EFLFreeBox.CoverNode 7 space [42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 42 1 [(25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N27,True.intro⟩

theorem N29 : EFLFreeBox.CoverNode 7 space [25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(7, 1)] := by
  apply EFLFreeBox.node_split 25 1 [(7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N28,True.intro⟩

theorem N30 : EFLFreeBox.CoverNode 7 space [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N13,N29,True.intro⟩

theorem all : EFLFreeBox.CoverNode 7 space space 0 [] := N30

end EFLHighBoxRuns.S43E7
