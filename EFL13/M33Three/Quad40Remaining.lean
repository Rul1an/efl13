module
public import EFL13.M33Three.Quad41Transport
public import EFL13.M33Three.Quad99Root58
@[expose] public section

namespace EFLTwoQuadTypes
open EFL13M33Three EFL13M33Stars
def remaining40 := kept41.erase (roots1[58])
theorem remaining40_count : remaining40.length = 40 ∧ remaining40.Nodup := by decide +kernel
theorem colours61_of_40 (h : ∀ s ∈ remaining40, CoreSol (decoded s)) :
    ∀ s ∈ roots1, CoreSol (decoded s) := by
  apply colours61_of_41
  intro s hs
  by_cases eq : s = roots1[58]
  · exact eq ▸ colour58
  · exact h s ((List.mem_erase_of_ne eq).mpr hs)
end EFLTwoQuadTypes
