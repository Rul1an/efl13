module
public import EFL13.M33Three.QuadNineAllSeven
public import EFL13.M33Three.QuadNineTall
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL Finset EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4600000
theorem Quad.sevenUp {F : Family} {L : Line} (S : Quad F L)
    (h : 7 ≤ (outer F L).card) : Colorable F := by
  by_cases e : (outer F L).card = 7
  · exact S.allSeven e
  exact S.tall (by omega)
theorem atLeastSevenOutside {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (total : 8 ≤ count Q 3) (many : 7 ≤ (outer Q L).card) : Colorable Q := by
  have S := makeQuad sz lin hl four cap total
  apply of_completion
  apply S.sevenUp
  refine many.trans (card_le_card ?_)
  intro M h
  obtain ⟨m,c⟩ := mem_filter.mp h
  obtain ⟨q,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset_completion Q q,d⟩,c⟩
end EFL13M33Three.QuadNine
