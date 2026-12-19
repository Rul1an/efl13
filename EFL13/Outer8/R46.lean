module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R46
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨180,7,[]⟩,
⟨210,7,[(1,2),(5,6)]⟩,
⟨225,7,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨240,8,[]⟩,
⟨52,38,[]⟩,
⟨82,38,[(1,2),(5,6)]⟩,
⟨97,38,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨112,40,[]⟩,
⟨146,41,[]⟩,
⟨148,41,[(1,2),(5,6)]⟩,
⟨161,41,[(0,1),(4,5)]⟩,
⟨164,41,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨193,41,[(0,1),(0,2),(4,5),(4,6)]⟩,
⟨194,41,[(0,2),(4,6)]⟩,
⟨176,42,[]⟩,
⟨208,42,[(1,2),(5,6)]⟩,
⟨224,42,[(0,2),(1,0),(4,6),(5,4)]⟩]
theorem accepted : check atlas [7, 25, 42, 76] steps = true := by decide +kernel
end EFLOuter8.R46
