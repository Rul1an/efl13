module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R23
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨82,17,[(0,3),(1,0),(2,4),(1,5),(2,1),(2,6)]⟩,
⟨146,17,[(0,3),(1,0),(2,4),(1,5),(2,1),(2,6),(2,7)]⟩,
⟨98,17,[(0,3),(1,0),(2,4),(1,5),(2,6)]⟩,
⟨162,17,[(0,3),(1,0),(2,4),(1,5),(2,6),(2,7)]⟩,
⟨84,17,[(0,3),(1,4),(2,0),(2,5),(2,6)]⟩,
⟨148,17,[(0,3),(1,4),(2,0),(2,5),(2,6),(2,7)]⟩,
⟨100,17,[(0,3),(1,4),(2,0),(2,5),(1,6),(2,1)]⟩,
⟨164,17,[(0,3),(1,4),(2,0),(2,5),(1,6),(2,1),(2,7)]⟩]
theorem accepted : check atlas [7, 56, 201] steps = true := by decide +kernel
end EFLOuter8.R23
