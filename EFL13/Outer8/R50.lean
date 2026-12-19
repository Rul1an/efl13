module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R50
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨212,11,[]⟩,
⟨52,43,[(0,3),(1,4),(2,0),(2,5)]⟩,
⟨76,43,[(0,4),(1,3),(2,0),(1,2),(1,6)]⟩,
⟨146,43,[(0,4),(1,2),(1,6),(1,7)]⟩,
⟨193,43,[(0,2),(1,4),(0,6),(3,5),(1,7)]⟩,
⟨84,44,[(0,1),(0,2),(3,5),(4,3),(4,6)]⟩,
⟨148,44,[(0,1),(0,5),(2,3),(4,0),(4,6),(4,7)]⟩,
⟨196,44,[(0,5),(2,3),(2,6),(4,7),(0,2)]⟩,
⟨208,44,[(0,5),(1,6),(2,7),(3,1),(4,3),(0,2)]⟩]
theorem accepted : check atlas [7, 25, 98, 168] steps = true := by decide +kernel
end EFLOuter8.R50
