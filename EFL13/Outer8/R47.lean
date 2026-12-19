module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R47
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨225,9,[]⟩,
⟨97,40,[(0,3),(1,0),(2,4),(2,5)]⟩,
⟨146,41,[(3,4),(5,7)]⟩,
⟨140,41,[(1,2),(5,6),(5,7)]⟩,
⟨161,42,[(0,3),(1,0),(2,4),(2,5),(6,7)]⟩,
⟨193,42,[(0,3),(1,4),(2,0),(2,5),(2,7),(6,2)]⟩,
⟨164,43,[]⟩,
⟨194,43,[(1,2),(3,4),(5,6)]⟩,
⟨176,43,[(1,3),(2,4)]⟩,
⟨200,43,[(1,4),(2,3),(5,6)]⟩,
⟨224,44,[]⟩]
theorem accepted : check atlas [7, 25, 42, 84] steps = true := by decide +kernel
end EFLOuter8.R47
