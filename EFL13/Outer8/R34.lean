module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R34
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨82,29,[(3,4),(5,6)]⟩,
⟨146,30,[]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 76, 193] steps = true := by decide +kernel
end EFLOuter8.R34
