module
public import EFL13.FreeBoxes.S46E7B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S46E7
theorem N22 : EFLFreeBox.CoverNode 7 space [129, 66, 20, 36, 132, 136, 48, 80] 3 [(65, 3), (33, 2), (224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N20,N21,True.intro⟩

theorem N23 : EFLFreeBox.CoverNode 7 space [65, 129, 66, 20, 36, 132, 136, 48, 80] 2 [(33, 2), (224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N19,N22,True.intro⟩

theorem N24 : EFLFreeBox.CoverNode 7 space [33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 33 1 [(224, 0), (146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,N23,True.intro⟩

theorem N25 : EFLFreeBox.CoverNode 7 space [224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 224 1 [(146, 0), (76, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N24,True.intro⟩

theorem N26 : EFLFreeBox.CoverNode 7 space [146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(76, 0), (42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 146 1 [(76, 0), (42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N25,True.intro⟩

theorem N27 : EFLFreeBox.CoverNode 7 space [76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(42, 0), (25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 76 1 [(42, 0), (25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N26,True.intro⟩

theorem N28 : EFLFreeBox.CoverNode 7 space [42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(25, 0), (7, 1)] := by
  apply EFLFreeBox.node_split 42 1 [(25, 0), (7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N27,True.intro⟩

theorem N29 : EFLFreeBox.CoverNode 7 space [25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(7, 1)] := by
  apply EFLFreeBox.node_split 25 1 [(7, 1)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N28,True.intro⟩

theorem N30 : EFLFreeBox.CoverNode 7 space [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N15,N29,True.intro⟩

theorem all : EFLFreeBox.CoverNode 7 space space 0 [] := N30

end EFLBoxRuns.S46E7
