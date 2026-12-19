module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R22
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨44,15,[(0,1),(0,2),(4,5)]⟩,
⟨76,15,[(0,1),(0,2),(4,5),(4,6)]⟩,
⟨140,15,[(0,1),(0,2),(4,5),(4,6),(4,7)]⟩,
⟨52,15,[(0,1),(0,2),(3,5),(4,3)]⟩,
⟨84,15,[(0,1),(0,2),(3,5),(4,3),(4,6)]⟩,
⟨148,15,[(0,1),(0,2),(3,5),(4,3),(4,6),(4,7)]⟩]
theorem accepted : check atlas [7, 25, 226] steps = true := by decide +kernel
end EFLOuter8.R22
