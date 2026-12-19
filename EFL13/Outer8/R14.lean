module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R14
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨52,6,[]⟩,
⟨82,7,[(1,3),(2,4),(1,2),(5,6)]⟩,
⟨146,7,[(1,3),(2,4),(1,2),(5,6),(5,7)]⟩,
⟨97,7,[(0,3),(1,0),(2,4),(1,2),(1,6),(5,1)]⟩,
⟨161,7,[(0,3),(1,0),(2,4),(1,2),(1,6),(5,1),(5,7)]⟩,
⟨112,9,[(0,1),(0,3),(2,5),(4,2)]⟩,
⟨176,9,[(0,1),(0,3),(2,5),(4,2),(6,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 204] steps = true := by decide +kernel
end EFLOuter8.R14
