module
public import EFL13.OuterBoxes.S19B023
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0383 : CoverNode space [36, 132, 72, 136, 48, 144] 4 [(12, 4), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 4 [(12, 4), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0368,N0372,N0376,N0381,N0382,True.intro⟩

theorem N0384 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 3 [(130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 3 [(130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0312,N0328,N0344,N0363,N0383,True.intro⟩

theorem N0385 : CoverNode space [130, 12, 36, 132, 72, 136, 48, 144] 2 [(66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0288,N0384,True.intro⟩

theorem N0386 : CoverNode space [66, 130, 12, 36, 132, 72, 136, 48, 144] 1 [(18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0225,N0385,True.intro⟩

theorem N0387 : CoverNode space [18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 0 [(225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0137,N0386,True.intro⟩

theorem N0388 : CoverNode space [225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 225 0 [(84, 0), (42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0387,True.intro⟩

theorem N0389 : CoverNode space [84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply node_split 84 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0388,True.intro⟩

theorem N0390 : CoverNode space [42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(25, 0), (7, 0)] := by
  apply node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0389,True.intro⟩

theorem N0391 : CoverNode space [25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [(7, 0)] := by
  apply node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0390,True.intro⟩

theorem N0392 : CoverNode space [7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] 0 [] := by
  apply node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0391,True.intro⟩

theorem all : CoverNode space space 0 [] := N0392

end EFLOuterBoxes.S19
