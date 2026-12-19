module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R16
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨212,2,[]⟩,
⟨52,7,[(0,3),(1,4),(2,0),(2,5)]⟩,
⟨76,7,[(0,3),(1,4),(2,0),(1,6)]⟩,
⟨82,7,[(0,3),(1,2),(1,6),(0,4)]⟩,
⟨84,8,[(0,3),(1,4),(2,0),(2,5),(2,6)]⟩,
⟨148,10,[(1,2),(3,4),(5,6),(5,7)]⟩,
⟨196,10,[(1,2),(3,6),(4,7),(5,4)]⟩,
⟨208,10,[(1,6),(2,7),(3,2),(4,1),(5,4),(5,3)]⟩]
theorem accepted : check atlas [7, 25, 97, 170] steps = true := by decide +kernel
end EFLOuter8.R16
