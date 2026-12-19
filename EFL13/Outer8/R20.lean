module
public import EFL13.Outer8.Base
@[expose] public section
namespace EFLOuter8.R20
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def steps : List Step := [⟨180,5,[]⟩,
⟨212,5,[(5,6)]⟩,
⟨52,13,[(1,2),(3,4)]⟩,
⟨84,13,[(1,2),(3,4),(5,6)]⟩,
⟨140,14,[(1,2),(5,6),(5,7)]⟩,
⟨146,14,[(1,3),(2,4),(1,2),(5,6),(5,7)]⟩,
⟨148,15,[(1,2),(3,4),(5,6),(5,7)]⟩,
⟨161,16,[(6,7)]⟩,
⟨193,16,[(5,7),(6,5)]⟩,
⟨164,17,[(1,2),(6,7)]⟩,
⟨196,17,[(1,2),(5,7),(6,5)]⟩,
⟨176,17,[(1,3),(2,4),(1,2),(6,7)]⟩,
⟨208,17,[(1,3),(2,4),(1,2),(5,7),(6,5)]⟩]
theorem accepted : check atlas [7, 25, 106] steps = true := by decide +kernel
end EFLOuter8.R20
