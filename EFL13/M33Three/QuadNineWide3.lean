module
public import EFL13.M33Three.QuadNineDone3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)
theorem Quad.anchoredLimit (S : Quad F L) : count F 3 ≤ 16 + (outer F L).card := by
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have bd : (∑ y ∈ L, r F L y) ≤ ∑ _y ∈ L, 4 :=
    sum_le_sum fun y m => (S.row y m).1
  rw [sum_const,S.four,smul_eq_mul] at bd
  rw [S.tally]
  omega

theorem Quad.corridor19 (S : Quad F L) (many : 19 ≤ count F 3) :
    Colorable F ∨ (4 ≤ (outer F L).card ∧ (outer F L).card ≤ 8 ∧
      Crossing F L ∧ (LowAnchor F L ∨ Hub F L)) := by
  rcases S.sieve (by omega) with done|⟨cross,bound,lane⟩
  · exact Or.inl done
  have := S.anchoredLimit
  by_cases lo : (outer F L).card ≤ 3
  · exact Or.inl (S.nineteenThree (by omega) (by omega))
  exact Or.inr ⟨by omega,by omega,cross,lane⟩

theorem atMostThree {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 19 ≤ count Q 3) (few : (outer Q L).card ≤ 3) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  have sub : outer (completion Q) L ⊆ outer Q L := by
    intro M h
    obtain ⟨o,c⟩ := mem_filter.mp h
    obtain ⟨m,d⟩ := mem_filter.mp o
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨orig,d⟩,c⟩
    · have := (mem_missing.mp new).1
      omega
  apply of_completion
  rcases S.corridor19 (many.trans more) with col|⟨lo,_⟩
  · exact col
  have := card_le_card sub
  omega
end EFL13M33Three.QuadNine
