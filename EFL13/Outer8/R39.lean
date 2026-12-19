module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R39
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨76,34,[]⟩,
⟨140,34,[(6,7)]⟩,
⟨82,34,[(1,2),(3,4)]⟩,
⟨146,34,[(1,2),(3,4),(6,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 193] steps = true := by decide +kernel
end EFLOuter8.R39
