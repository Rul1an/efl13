module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R17
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨84,9,[(0,1),(0,2),(3,5),(4,3),(4,6)]⟩,
⟨193,10,[(3,6),(4,7)]⟩,
⟨146,10,[(0,1),(3,5),(4,3),(4,6),(4,7)]⟩,
⟨208,11,[(3,4),(5,6)]⟩]
theorem accepted : check atlas [7, 25, 98, 172] steps = true := by decide +kernel
end EFLOuter8.R17
