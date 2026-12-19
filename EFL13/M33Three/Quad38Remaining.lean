module
public import EFL13.M33Three.Quad40Remaining
public import EFL13.M33Three.Quad99Root39
public import EFL13.M33Three.Quad99Root48
@[expose] public section

namespace EFLTwoQuadTypes
open EFL13M33Three EFL13M33Stars
def remaining38 := (remaining40.erase (roots1[39])).erase (roots1[48])

theorem remaining38_count : remaining38.length = 38 ∧ remaining38.Nodup := by decide +kernel

theorem colours61_of_38 (h : ∀ s ∈ remaining38, CoreSol (decoded s)) :
    ∀ s ∈ roots1, CoreSol (decoded s) := by
  apply colours61_of_40
  intro s hs
  by_cases a : s = roots1[39]
  · exact a ▸ colour39
  by_cases b : s = roots1[48]
  · exact b ▸ colour48
  exact h s ((List.mem_erase_of_ne b).mpr ((List.mem_erase_of_ne a).mpr hs))
end EFLTwoQuadTypes
