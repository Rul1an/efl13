module
public import EFL13.M33Three.QuadNineWide3
public import EFL13.M33Three.QuadNinePointTwo
public import EFL13.M33Three.QuadNineBankTwo
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)

theorem Quad.eighteenTwo (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 2) :
    Colorable F := S.byTwo total n Stripe3.Two.bank

theorem Quad.corridor18 (S : Quad F L) (many : 18 ≤ count F 3) :
    Colorable F ∨ (3 ≤ (outer F L).card ∧ (outer F L).card ≤ 9 ∧
      Crossing F L ∧ (LowAnchor F L ∨ Hub F L)) := by
  rcases S.sieve (by omega) with done|⟨cross,bound,lane⟩
  · exact Or.inl done
  have := S.anchoredLimit
  by_cases lo : (outer F L).card ≤ 2
  · exact Or.inl (S.eighteenTwo (by omega) (by omega))
  exact Or.inr ⟨by omega,by omega,cross,lane⟩

theorem atMostTwo {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 18 ≤ count Q 3) (few : (outer Q L).card ≤ 2) : Colorable Q := by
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
  rcases S.corridor18 (many.trans more) with col|⟨lo,_⟩
  · exact col
  have := card_le_card sub
  omega
end EFL13M33Three.QuadNine
