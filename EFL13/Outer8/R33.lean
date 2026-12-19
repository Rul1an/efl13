module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R33
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨225,1,[]⟩,
⟨97,29,[(0,1),(4,5)]⟩,
⟨161,29,[(0,1),(0,2),(3,5),(4,3),(6,7)]⟩,
⟨193,30,[]⟩,
⟨224,30,[(0,5),(2,3)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 76, 146] steps = true := by decide +kernel
end EFLOuter8.R33
