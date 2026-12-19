module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R01
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := []
theorem accepted : check atlas [7, 25, 42, 52, 76, 146, 225] steps = true := by decide +kernel
end EFLOuter8.R01
