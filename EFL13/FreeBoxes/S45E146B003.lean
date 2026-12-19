module
public import EFL13.FreeBoxes.S45E146B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S45E146
theorem N26 : EFLFreeBox.CoverNode 146 space [129, 66, 20, 36, 132, 136, 160, 192] 3 [(65, 3), (33, 2), (146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N24,N25,True.intro⟩

theorem N27 : EFLFreeBox.CoverNode 146 space [65, 129, 66, 20, 36, 132, 136, 160, 192] 2 [(33, 2), (146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N20,N23,N26,True.intro⟩

theorem N28 : EFLFreeBox.CoverNode 146 space [33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 1 [(146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(146, 1), (112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N14,N17,N27,True.intro⟩

theorem N29 : EFLFreeBox.CoverNode 146 space [146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [(112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 146 0 [(112, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N8,N28,True.intro⟩

theorem N30 : EFLFreeBox.CoverNode 146 space [112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [(76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 112 0 [(76, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N29,True.intro⟩

theorem N31 : EFLFreeBox.CoverNode 146 space [76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 76 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N30,True.intro⟩

theorem N32 : EFLFreeBox.CoverNode 146 space [42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N31,True.intro⟩

theorem N33 : EFLFreeBox.CoverNode 146 space [25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N32,True.intro⟩

theorem N34 : EFLFreeBox.CoverNode 146 space [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N33,True.intro⟩

theorem all : EFLFreeBox.CoverNode 146 space space 0 [] := N34

end EFLBoxRuns.S45E146
