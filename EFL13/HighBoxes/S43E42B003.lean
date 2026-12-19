module
public import EFL13.HighBoxes.S43E42B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLHighBoxRuns.S43E42
theorem N29 : EFLFreeBox.CoverNode 42 space [129, 66, 132, 136, 80, 96, 160, 192] 3 [(65, 3), (33, 2), (146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N26,N27,N28,True.intro⟩

theorem N30 : EFLFreeBox.CoverNode 42 space [65, 129, 66, 132, 136, 80, 96, 160, 192] 2 [(33, 2), (146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N22,N25,N29,True.intro⟩

theorem N31 : EFLFreeBox.CoverNode 42 space [33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(146, 0), (76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,N30,True.intro⟩

theorem N32 : EFLFreeBox.CoverNode 42 space [146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 146 1 [(76, 0), (52, 0), (42, 1), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N31,True.intro⟩

theorem N33 : EFLFreeBox.CoverNode 42 space [76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(52, 0), (42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 76 1 [(52, 0), (42, 1), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N32,True.intro⟩

theorem N34 : EFLFreeBox.CoverNode 42 space [52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 1 [(42, 1), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 52 1 [(42, 1), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N33,True.intro⟩

theorem N35 : EFLFreeBox.CoverNode 42 space [42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N11,N34,True.intro⟩

theorem N36 : EFLFreeBox.CoverNode 42 space [25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N35,True.intro⟩

theorem N37 : EFLFreeBox.CoverNode 42 space [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N36,True.intro⟩

theorem all : EFLFreeBox.CoverNode 42 space space 0 [] := N37

end EFLHighBoxRuns.S43E42
