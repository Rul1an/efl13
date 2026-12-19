module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R44
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨146,36,[(3,4),(5,7)]⟩,
⟨140,36,[(1,2),(5,6),(5,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 84, 224] steps = true := by decide +kernel
end EFLOuter8.R44
