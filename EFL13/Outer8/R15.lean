module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R15
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨97,8,[(0,3),(1,0),(2,4),(2,5)]⟩,
⟨161,8,[(0,3),(1,0),(2,4),(2,5),(6,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 212] steps = true := by decide +kernel
end EFLOuter8.R15
