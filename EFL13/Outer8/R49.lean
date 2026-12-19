module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R49
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨52,39,[(0,1),(0,2),(3,5),(4,3)]⟩,
⟨82,42,[(1,3),(2,4),(1,2),(5,6)]⟩,
⟨146,42,[(1,3),(2,4),(1,2),(5,6),(5,7)]⟩,
⟨97,42,[(0,3),(1,0),(2,4),(1,2),(1,6),(5,1)]⟩,
⟨161,42,[(0,3),(1,0),(2,4),(1,2),(1,6),(5,1),(5,7)]⟩,
⟨112,44,[(0,1),(0,3),(2,5),(4,2)]⟩,
⟨176,44,[(0,1),(0,3),(2,5),(4,2),(6,7)]⟩]
theorem accepted : check atlas [7, 25, 42, 196] steps = true := by decide +kernel
end EFLOuter8.R49
