module
public import EFL13.M33Three.FiveFlexFinish

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFL13Geometry EFL13Completion
variable {F : Family} {L : Line}

theorem completedSparse (size : ∀ M ∈ F, 2 ≤ M.card) (lin : Linear F) (hl : L ∈ F)
    (five : L.card=5) (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) : Sparse (completion F) L := by
  refine ⟨⟨length_completion size,linear_completion lin,covers_completion _⟩,
    subset_completion F hl,five,?_⟩
  intro M hm ne
  rcases mem_union.mp hm with old|new
  · exact cap M old ne
  exact (mem_missing.mp new).1.le.trans (by decide)

theorem sameExterior (F : Family) (L : Line) :
    outer (completion F) L = F.filter (fun M => M.card = 3 ∧ Disjoint M L) := by
  rw [← outEq]
  ext M
  simp only [FiveFree.exterior,mem_filter]
  constructor
  · rintro ⟨m,h,d⟩
    rcases mem_union.mp m with old|new
    · exact ⟨old,h,d⟩
    have := (mem_missing.mp new).1
    omega
  · rintro ⟨m,h,d⟩
    exact ⟨subset_completion F m,h,d⟩

theorem twoDisjointLinear
    (size : ∀ M ∈ F, 2 ≤ M.card) (lin : Linear F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ count F 3)
    (two : (F.filter (fun M => M.card = 3 ∧ Disjoint M L)).card = 2)
    (apart : (↑(F.filter (fun M => M.card = 3 ∧ Disjoint M L)) : Set Line).PairwiseDisjoint id) :
    Colorable F := by
  apply of_completion
  apply twoApart (completedSparse size lin hl five cap)
  · exact many.trans (card_le_card (filter_subset_filter _ (subset_completion F)))
  · rwa [sameExterior]
  · rwa [sameExterior]

theorem thirteenLinear (base : Last11)
    (size : ∀ M ∈ F, 2 ≤ M.card) (lin : Linear F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 13 ≤ count F 3) : Colorable F := by
  apply of_completion
  apply thirteen base (completedSparse size lin hl five cap)
  exact many.trans (card_le_card (filter_subset_filter _ (subset_completion F)))

end EFL13M33Three.Vacancy.Flex
