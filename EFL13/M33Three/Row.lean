module
public import EFL13.M33Three.NormalizedRow
public import EFL13.M33Three.Family
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- All rank-four families with three quads reduce to the same fixed pivot cores.
There is no assumption on the number of triples, pairs or total lines. -/
theorem rank_four_three_quads
    (col : ∀ i : Fin 5, ∀ T ∈ roots i, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  obtain ⟨i,e,eq⟩ := normalize_family lin q
  apply colorable_of_permFamily e
  apply normalized_row i _ _ _ _ _ (col i)
  · intro A ha B hb ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hb
    simpa only [← map_inter,card_map] using lin L hL M hM (fun h => ne (h ▸ rfl))
  · intro x y ne
    obtain ⟨L,hL,hx,hy⟩ := cover (e.symm x) (e.symm y) (fun h => ne (e.symm.injective h))
    exact ⟨_,mem_image_of_mem _ hL,mem_map.mpr ⟨_,hx,e.apply_symm_apply x⟩,
      mem_map.mpr ⟨_,hy,e.apply_symm_apply y⟩⟩
  · intro L h
    obtain ⟨M,hM,rfl⟩ := mem_image.mp h
    simpa only [card_map] using size M hM
  · rw [permFamily,filter_image]
    simpa only [card_map] using eq.trans (physical_reps i)

end EFL13M33Three
