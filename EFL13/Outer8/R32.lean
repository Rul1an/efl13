module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R32
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨225,0,[]⟩,
⟨97,28,[]⟩,
⟨161,29,[]⟩,
⟨193,29,[(3,4),(5,6)]⟩,
⟨224,29,[(0,6),(2,4),(3,2),(5,0)]⟩]
theorem accepted : check atlas [7, 25, 42, 52, 76, 82] steps = true := by decide +kernel
end EFLOuter8.R32
