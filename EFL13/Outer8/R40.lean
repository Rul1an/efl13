module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R40
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨146,35,[]⟩,
⟨148,35,[(1,2),(5,6)]⟩,
⟨161,35,[(0,1),(4,5)]⟩,
⟨164,35,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨193,35,[(0,1),(0,2),(4,5),(4,6)]⟩,
⟨194,35,[(0,2),(4,6)]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 112] steps = true := by decide +kernel
end EFLOuter8.R40
