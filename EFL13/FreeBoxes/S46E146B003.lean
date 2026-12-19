module
public import EFL13.FreeBoxes.S46E146B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S46E146
theorem N29 : EFLFreeBox.CoverNode 146 space [129, 66, 20, 36, 132, 136, 48, 80] 3 [(65, 3), (33, 2), (224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 3 [(65, 3), (33, 2), (224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N27,N28,True.intro⟩

theorem N30 : EFLFreeBox.CoverNode 146 space [65, 129, 66, 20, 36, 132, 136, 48, 80] 2 [(33, 2), (224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 2 [(33, 2), (224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,N26,N29,True.intro⟩

theorem N31 : EFLFreeBox.CoverNode 146 space [33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(224, 0), (146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N17,N20,N30,True.intro⟩

theorem N32 : EFLFreeBox.CoverNode 146 space [224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 1 [(146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 224 1 [(146, 1), (76, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N31,True.intro⟩

theorem N33 : EFLFreeBox.CoverNode 146 space [146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [(76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 146 0 [(76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N11,N32,True.intro⟩

theorem N34 : EFLFreeBox.CoverNode 146 space [76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 76 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N33,True.intro⟩

theorem N35 : EFLFreeBox.CoverNode 146 space [42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N34,True.intro⟩

theorem N36 : EFLFreeBox.CoverNode 146 space [25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N35,True.intro⟩

theorem N37 : EFLFreeBox.CoverNode 146 space [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N36,True.intro⟩

theorem all : EFLFreeBox.CoverNode 146 space space 0 [] := N37

end EFLBoxRuns.S46E146
