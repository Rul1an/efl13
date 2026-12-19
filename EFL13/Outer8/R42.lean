module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R42
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨82,34,[(0,1),(0,3),(2,5),(0,2),(4,0),(4,6)]⟩,
⟨97,34,[(0,3),(2,5),(0,2),(4,6)]⟩,
⟨193,36,[(0,1),(0,2),(4,5),(4,6)]⟩,
⟨194,36,[(0,2),(4,6)]⟩]
theorem accepted : check atlas [7, 25, 42, 76, 176] steps = true := by decide +kernel
end EFLOuter8.R42
