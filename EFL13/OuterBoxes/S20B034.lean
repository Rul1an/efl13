module
public import EFL13.OuterBoxes.S20B033
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0543 : CoverNode space [7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] 0 [] := by
  apply node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0542,True.intro⟩

theorem all : CoverNode space space 0 [] := N0543

end EFLOuterBoxes.S20
