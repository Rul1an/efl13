module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R19
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := []
theorem accepted : check atlas [15, 240] steps = true := by decide +kernel
end EFLOuter8.R19
