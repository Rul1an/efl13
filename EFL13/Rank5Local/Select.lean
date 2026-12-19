module
public import EFL13.Rank5Local.Incidence
public import Mathlib.Data.Finset.Max
@[expose] public section

namespace EFLRank5Local
open Finset

/-- Finite lexicographic minimisation of the two statistics on distinct exterior points. -/
theorem select_pair (first second : Fin 8 → Fin 8 → Nat) :
    ∃ (u v : Fin 8), u ≠ v ∧
      (∀ x y, x ≠ y → first u v ≤ first x y) ∧
      ∀ x y, x ≠ y → first u v = first x y → second u v ≤ second x y := by
  let pairs := (univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 ≠ p.2)
  have nonempty : pairs.Nonempty := ⟨(0,1),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image pairs (fun p => first p.1 p.2) nonempty
  let winners := pairs.filter (fun q => first q.1 q.2 = first p.1 p.2)
  obtain ⟨w,hw,tie⟩ := Finset.exists_min_image winners (fun q => second q.1 q.2)
    ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨wp,eq⟩ := mem_filter.mp hw
  refine ⟨w.1,w.2,(mem_filter.mp wp).2,?_,?_⟩
  · intro x y ne
    rw [eq]
    exact least (x,y) (mem_filter.mpr ⟨mem_univ _,ne⟩)
  · intro x y ne h
    exact tie (x,y) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,h.symm.trans eq⟩)

end EFLRank5Local
