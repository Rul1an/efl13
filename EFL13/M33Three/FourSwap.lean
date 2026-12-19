module
public import EFL13.M33Three.FourGuardRow
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
def flip : Equiv.Perm (Fin 13) := Equiv.swap 3 4

theorem swap_guard {core xs : List Nat} (h : Guard 4 3 4 core xs)
    (fixed : permFamily flip (decoded core) = decoded core)
    (stable : permFamily flip (decoded xs) = decoded xs) : Solve 4 core xs := by
  intro D size sub ld P lin sz inc part long
  by_cases direct : Limited 4 3 D
  · exact h D size sub direct ld P lin sz inc part long
  have reduced : Limited 3 4 D := by
    let A := D.filter (fun L => (3 : Fin 13) ∈ L ∧ 4 ∉ L)
    let B := D.filter (fun L => (4 : Fin 13) ∈ L ∧ 3 ∉ L)
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro L ha hb
      exact (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.1
    have le : (A ∪ B).card ≤ D.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at le
    change ¬ B.card ≤ 2 at direct
    change A.card ≤ 2
    omega
  have moving : Limited 4 3 (permFamily flip D) := by
    have s : (permFamily flip D).filter (fun L => (4 : Fin 13) ∈ L ∧ 3 ∉ L) ⊆
        permFamily flip (D.filter (fun L => (3 : Fin 13) ∈ L ∧ 4 ∉ L)) := by
      intro M m
      obtain ⟨mem,yes,no⟩ := mem_filter.mp m
      obtain ⟨L,hl,rfl⟩ := mem_image.mp mem
      refine mem_image.mpr ⟨L,mem_filter.mpr ⟨hl,?_,?_⟩,rfl⟩
      · exact (mem_map' flip.toEmbedding).mp (by simpa [flip] using yes)
      intro a
      exact no (by simpa [flip] using (mem_map' flip.toEmbedding).mpr a)
    exact (card_le_card s).trans (card_image_le.trans reduced)
  have transport {S : Family} (ok : Linear S) : Linear (permFamily flip S) := by
    intro A ha B hb ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact ok _ hx _ hy (fun e => ne (e ▸ rfl))
  apply colorable_of_permFamily flip
  refine h (permFamily flip D) ?_ ?_ moving (transport ld) _ (transport lin) ?_ ?_
    (image_subset_image part) ?_
  · simpa [permFamily,card_image_of_injective _ (map_injective flip.toEmbedding)] using size
  · rw [← stable]
    exact image_subset_image sub
  · intro M hm
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
    simpa using sz L hl
  · rw [← fixed]
    exact image_subset_image inc
  intro M hm big
  obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
  rw [card_map] at big
  rw [← fixed]
  rcases mem_union.mp (long L hl big) with old|fresh
  · exact mem_union_left _ (mem_image_of_mem _ old)
  exact mem_union_right _ (mem_image_of_mem _ fresh)
end EFL13M33Three.FourSpare
