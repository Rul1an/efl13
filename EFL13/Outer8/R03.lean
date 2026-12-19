module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R03
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨97,0,[(0,1),(4,5)]⟩,
⟨161,1,[(0,1),(4,5)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 76, 210] steps = true := by decide +kernel
end EFLOuter8.R03
