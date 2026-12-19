module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R06
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨82,3,[(1,2),(3,4)]⟩,
⟨146,3,[(1,2),(3,4),(6,7)]⟩,
⟨97,3,[(0,2),(1,0),(3,4),(3,5)]⟩,
⟨161,3,[(0,2),(1,0),(3,4),(3,5),(6,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 204] steps = true := by decide +kernel
end EFLOuter8.R06
