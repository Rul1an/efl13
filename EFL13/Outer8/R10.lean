module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R10
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨140,4,[(0,1),(0,2),(4,5),(4,6),(4,7)]⟩,
⟨146,4,[(0,1),(0,3),(2,5),(0,2),(4,0),(4,6),(4,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 116, 193] steps = true := by decide +kernel
end EFLOuter8.R10
