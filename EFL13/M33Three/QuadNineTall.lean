module
public import EFL13.M33Three.QuadNinePools8
public import EFL13.M33Three.QuadNinePools9
public import EFL13.M33Three.QuadNinePools10
public import EFL13.M33Three.QuadNinePools11
public import EFL13.M33Three.QuadNinePools12
public import EFL13.M33Three.QuadNineSieve
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)
theorem Quad.tall (S : Quad F L) (n : 8 ≤ (outer F L).card) : Colorable F := by
  have bound := S.triangleBound
  rw [S.tally] at bound
  let s := (outer F L).card
  have choices : s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by unfold s; omega
  rcases choices with h|h|h|h|h
  · exact S.pools8 h
  · exact S.pools9 h
  · exact S.pools10 h
  · exact S.pools11 h
  · exact S.pools12 h

theorem atLeastEightOutside {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 ≤ (outer Q L).card) : Colorable Q := by
  have bound : (outer Q L).card ≤ count Q 3 := by
    apply card_le_card
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,c⟩
  have S := makeQuad sz lin hl four cap (many.trans bound)
  apply of_completion
  apply S.tall
  refine many.trans (card_le_card ?_)
  intro M h
  obtain ⟨m,c⟩ := mem_filter.mp h
  obtain ⟨q,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset_completion Q q,d⟩,c⟩
end EFL13M33Three.QuadNine
