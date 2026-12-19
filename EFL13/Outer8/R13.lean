module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R13
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨140,7,[(6,7)]⟩,
⟨146,7,[(1,3),(2,4),(6,7)]⟩,
⟨161,7,[(0,3),(1,0),(2,4),(2,5),(6,7)]⟩,
⟨193,10,[]⟩,
⟨194,10,[(0,1),(4,5)]⟩,
⟨200,10,[(0,1),(0,3),(2,5),(4,2)]⟩]
theorem accepted : check atlas [7, 25, 42, 116] steps = true := by decide +kernel
end EFLOuter8.R13
