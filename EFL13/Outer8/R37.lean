module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R37
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨146,31,[(3,4),(5,7)]⟩,
⟨97,31,[(0,1),(3,4),(3,7),(5,3),(6,5)]⟩]
theorem accepted : check atlas [7, 25, 42, 84, 164, 200] steps = true := by decide +kernel
end EFLOuter8.R37
