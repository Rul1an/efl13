module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R07
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨82,3,[(1,2),(5,6)]⟩,
⟨97,3,[(0,2),(1,0),(4,6),(5,4)]⟩,
⟨193,4,[(0,1),(0,2),(4,5),(4,6)]⟩,
⟨194,4,[(0,2),(4,6)]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 180] steps = true := by decide +kernel
end EFLOuter8.R07
