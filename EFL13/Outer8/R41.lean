module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R41
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨225,4,[]⟩,
⟨52,33,[]⟩,
⟨97,34,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨161,34,[(0,2),(1,3),(0,6),(1,0),(4,1),(5,4),(5,7)]⟩,
⟨112,35,[]⟩,
⟨164,35,[(1,3),(2,4),(6,7)]⟩,
⟨193,35,[(0,3),(1,4),(2,0),(2,1),(2,5),(2,7),(6,2)]⟩,
⟨224,36,[]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 146] steps = true := by decide +kernel
end EFLOuter8.R41
