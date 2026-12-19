module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R12
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨84,5,[(0,1),(0,2),(3,5),(4,3),(4,6)]⟩,
⟨148,5,[(0,1),(0,2),(3,5),(4,3),(4,6),(4,7)]⟩,
⟨100,5,[(0,1),(0,2),(3,5),(4,6)]⟩,
⟨164,5,[(0,1),(0,2),(3,5),(4,6),(4,7)]⟩]
theorem accepted : check atlas [7, 57, 202] steps = true := by decide +kernel
end EFLOuter8.R12
