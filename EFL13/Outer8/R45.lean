module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R45
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨204,6,[]⟩,
⟨210,6,[(1,2),(3,4)]⟩,
⟨225,6,[(0,2),(1,0),(3,4),(3,5)]⟩,
⟨76,38,[]⟩,
⟨140,38,[(6,7)]⟩,
⟨82,38,[(1,2),(3,4)]⟩,
⟨146,38,[(1,2),(3,4),(6,7)]⟩,
⟨97,38,[(0,2),(1,0),(3,4),(3,5)]⟩,
⟨161,38,[(0,2),(1,0),(3,4),(3,5),(6,7)]⟩,
⟨193,39,[]⟩,
⟨194,39,[(0,1),(4,5)]⟩,
⟨196,39,[(0,1),(0,2),(3,5),(4,3)]⟩,
⟨200,39,[(0,1),(0,3),(2,5),(4,2)]⟩,
⟨208,39,[(0,1),(0,5),(2,3),(4,0)]⟩,
⟨224,39,[(0,5),(2,3)]⟩]
theorem accepted : check atlas [7, 25, 42, 52] steps = true := by decide +kernel
end EFLOuter8.R45
