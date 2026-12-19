module
public import EFL13.M33Three.Quad38Remaining
public import EFL13.M33Three.Quad99Root59
@[expose] public section

namespace EFLTwoQuadTypes
open EFL13M33Three EFL13M33Stars
def remaining37 := remaining38.erase (roots1[59])
theorem remaining37_count : remaining37.length = 37 ∧ remaining37.Nodup := by decide +kernel
theorem colours61_of_37 (h : ∀ s ∈ remaining37, CoreSol (decoded s)) :
    ∀ s ∈ roots1, CoreSol (decoded s) := by
  apply colours61_of_38
  intro s hs
  by_cases a : s = roots1[59]
  · exact a ▸ colour59
  exact h s ((List.mem_erase_of_ne a).mpr hs)
end EFLTwoQuadTypes
