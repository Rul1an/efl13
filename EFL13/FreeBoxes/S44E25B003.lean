module
public import EFL13.FreeBoxes.S44E25B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLBoxRuns.S44E25
theorem N32 : EFLFreeBox.CoverNode 25 space [66, 130, 132, 136, 80, 144, 96, 160] 3 [(18, 3), (33, 2), (193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 66 3 [(18, 3), (33, 2), (193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N28,N29,N30,N31,True.intro⟩

theorem N33 : EFLFreeBox.CoverNode 25 space [18, 66, 130, 132, 136, 80, 144, 96, 160] 2 [(33, 2), (193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 18 2 [(33, 2), (193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N23,N27,N32,True.intro⟩

theorem N34 : EFLFreeBox.CoverNode 25 space [33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 1 [(193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 33 1 [(193, 0), (76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N18,N33,True.intro⟩

theorem N35 : EFLFreeBox.CoverNode 25 space [193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 1 [(76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 193 1 [(76, 0), (52, 0), (42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N34,True.intro⟩

theorem N36 : EFLFreeBox.CoverNode 25 space [76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 1 [(52, 0), (42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 76 1 [(52, 0), (42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N35,True.intro⟩

theorem N37 : EFLFreeBox.CoverNode 25 space [52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 1 [(42, 0), (25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 52 1 [(42, 0), (25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N36,True.intro⟩

theorem N38 : EFLFreeBox.CoverNode 25 space [42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 1 [(25, 1), (7, 0)] := by
  apply EFLFreeBox.node_split 42 1 [(25, 1), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N37,True.intro⟩

theorem N39 : EFLFreeBox.CoverNode 25 space [25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N12,N38,True.intro⟩

theorem N40 : EFLFreeBox.CoverNode 25 space [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N39,True.intro⟩

theorem all : EFLFreeBox.CoverNode 25 space space 0 [] := N40

end EFLBoxRuns.S44E25
