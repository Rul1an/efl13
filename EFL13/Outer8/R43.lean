module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R43
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨146,35,[(1,3),(2,4),(1,2),(5,6),(5,7)]⟩,
⟨97,35,[(0,3),(1,0),(2,4),(1,2),(1,6),(5,1)]⟩,
⟨193,36,[(0,1),(0,5),(2,3),(2,7),(0,6)]⟩,
⟨194,36,[(0,5),(2,3),(2,7),(4,6),(0,4),(0,2)]⟩,
⟨200,37,[]⟩]
theorem accepted : check atlas [7, 25, 42, 84, 164] steps = true := by decide +kernel
end EFLOuter8.R43
