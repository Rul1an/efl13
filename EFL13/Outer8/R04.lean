module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R04
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨52,1,[]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 146, 225] steps = true := by decide +kernel
end EFLOuter8.R04
