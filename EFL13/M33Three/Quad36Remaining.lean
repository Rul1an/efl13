module
public import EFL13.M33Three.Quad37Remaining
public import EFL13.M33Three.Quad99Root36
@[expose] public section

namespace EFLTwoQuadTypes
open EFL13M33Three EFL13M33Stars
def remaining36 := remaining37.erase (roots1[36])
theorem remaining36_count : remaining36.length = 36 ∧ remaining36.Nodup := by decide +kernel
theorem colours61_of_36 (h : ∀ s ∈ remaining36, CoreSol (decoded s)) :
    ∀ s ∈ roots1, CoreSol (decoded s) := by
  apply colours61_of_37
  intro s hs
  by_cases a : s = roots1[36]
  · exact a ▸ colour36
  exact h s ((List.mem_erase_of_ne a).mpr hs)
end EFLTwoQuadTypes
