module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R35
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨161,30,[(0,1),(0,4),(2,7),(3,0),(3,2),(5,3)]⟩,
⟨164,31,[]⟩,
⟨193,31,[(0,1),(0,2),(4,5),(4,6)]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 112, 146] steps = true := by decide +kernel
end EFLOuter8.R35
