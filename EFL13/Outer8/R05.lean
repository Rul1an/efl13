module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R05
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨193,2,[(5,7),(6,5)]⟩]
theorem accepted : check atlas [7, 25, 106, 180] steps = true := by decide +kernel
end EFLOuter8.R05
