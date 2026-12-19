module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R09
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨146,4,[(3,4),(5,7)]⟩,
⟨140,4,[(1,2),(5,6),(5,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 84, 225] steps = true := by decide +kernel
end EFLOuter8.R09
