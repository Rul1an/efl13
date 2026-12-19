module
public import EFL13.M34.ExtremalHub
@[expose] public section

namespace EFL13M32Pairs
open Finset EFL13Geometry EFLThreeFivesM25

theorem m34_p12_t22_with_large_hub {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22)
    {x : Fin 13} (large : 8 ≤ deg (P Q) x) : EFL13Completion.Colorable Q := by
  have gp : PairGraph (P Q) := fun L h => (mem_filter.mp h).2
  have even (z : Fin 13) : deg (P Q) z % 2 = 0 := by
    have := split_degree g cap z
    omega
  have dx := EFLOddLines.thrice_degree gp even x
  change (P Q).card = 12 at p12
  apply extremal_hub_colorable g cap (x := x)
  · have eq : T Q = Q.filter (·.card = 3) := by
      ext L
      simp only [mem_filter]
      refine ⟨fun ⟨lq,lo⟩ => ⟨lq,le_antisymm (cap L lq) lo⟩,fun ⟨lq,eq⟩ => ⟨lq,eq.ge⟩⟩
    change (Q.filter (·.card = 3)).card = 22 at t22
    rw [eq,t22]
    decide
  · omega

end EFL13M32Pairs
