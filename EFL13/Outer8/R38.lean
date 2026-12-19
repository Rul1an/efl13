module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R38
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨210,3,[]⟩,
⟨225,3,[(0,1),(4,5)]⟩,
⟨82,32,[]⟩,
⟨97,32,[(0,1),(4,5)]⟩,
⟨146,33,[]⟩,
⟨161,33,[(0,1),(4,5)]⟩,
⟨193,34,[]⟩,
⟨194,34,[(0,1),(4,5)]⟩,
⟨208,34,[(0,1),(0,5),(2,3),(4,0)]⟩,
⟨224,34,[(0,5),(2,3)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 76] steps = true := by decide +kernel
end EFLOuter8.R38
