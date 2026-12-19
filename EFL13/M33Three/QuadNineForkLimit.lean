module
public import EFL13.M33Three.QuadNineForkEnd
public import EFL13.M33Three.QuadNineNextFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
variable {Q : Family} {L : Line}
theorem atMostThreeFromTables (tables : ∀ G ∈ types3, Supply4433 (model G))
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 17 ≤ count Q 3) (few : (outer Q L).card ≤ 3) : Colorable Q := by
  by_cases large : 18 ≤ count Q 3
  · exact eighteenAtMostThree sz lin hl four cap large few
  have S := makeQuad sz lin hl four cap (by omega)
  have same : count (completion Q) 3 = count Q 3 := by
    unfold count
    apply congrArg Finset.card
    apply Subset.antisymm _ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨orig,c⟩
    · have := (mem_missing.mp new).1
      omega
  have sub : outer (completion Q) L ⊆ outer Q L := by
    intro M h
    obtain ⟨o,c⟩ := mem_filter.mp h
    obtain ⟨m,d⟩ := mem_filter.mp o
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨orig,d⟩,c⟩
    · have := (mem_missing.mp new).1
      omega
  apply of_completion
  rcases S.corridor17 (by omega) with col|⟨lo,_⟩
  · exact col
  exact S.threeFromTables (by omega) (le_antisymm ((card_le_card sub).trans few) lo) tables

end EFL13M33Three.QuadNine
