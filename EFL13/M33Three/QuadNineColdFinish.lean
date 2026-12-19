module
public import EFL13.M33Three.QuadNineColdAll
public import EFL13.M33Three.QuadNineColdUse
public import EFL13.M33Three.QuadNineWideTwo
public import EFL13.M33Three.QuadNineTall
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)


theorem Quad.seventeenTwo (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 2) :
    Colorable F := S.shortTwo total n Stripe3.Two.paintedRows

theorem Quad.packedRows (S : Quad F L)
    (many : 15 + (outer F L).card ≤ count F 3) (few : (outer F L).card ≤ 2) : Colorable F := by
  rcases S.sieve (by omega) with col|⟨⟨M,m,N,n,ne,_⟩,_⟩
  · exact col
  have two : 1 < (outer F L).card := one_lt_card.mpr ⟨M,m,N,n,ne⟩
  have := S.anchoredLimit
  by_cases eq : count F 3 = 18
  · exact S.eighteenTwo eq (by omega)
  exact S.seventeenTwo (by omega) (by omega)

theorem Quad.corridor17 (S : Quad F L) (many : 17 ≤ count F 3) :
    Colorable F ∨ (3 ≤ (outer F L).card ∧ (outer F L).card ≤ 7 ∧
      Crossing F L ∧ (LowAnchor F L ∨ Hub F L)) := by
  rcases S.sieve (by omega) with done|⟨cross,_,lane⟩
  · exact Or.inl done
  by_cases lo : (outer F L).card ≤ 2
  · exact Or.inl (S.packedRows (by omega) lo)
  by_cases hi : 8 ≤ (outer F L).card
  · exact Or.inl (S.tall hi)
  exact Or.inr ⟨by omega,by omega,cross,lane⟩

theorem seventeenAtMostTwo {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 17 ≤ count Q 3) (few : (outer Q L).card ≤ 2) : Colorable Q := by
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
  rcases S.corridor17 (many.trans more) with col|⟨lo,_⟩
  · exact col
  have := card_le_card sub
  omega
end EFL13M33Three.QuadNine
