module
public import EFL13.M33Three.QuadNineRowEight
public import EFL13.M33Three.QuadNineNineSeven
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Linear count)
variable {Q : Family} {L : Line}
theorem atMostThree (S : Quad (completion Q) L) (dis : Separated Q L) : (outer Q L).card ≤ 3 := by
  let V := outer (completion Q) L
  have off : (↑V : Set Line).PairwiseDisjoint id :=
    fun M m N n => separateCompletion dis M m N n
  have sub : V.biUnion id ⊆ outside L := by
    intro x h
    obtain ⟨M,m,k⟩ := mem_biUnion.mp h
    exact exteriorSub m k
  have bound := card_le_card sub
  rw [card_biUnion off,S.nine] at bound
  have total : (∑ M ∈ V, (id M).card) = ∑ _M ∈ V, 3 :=
    sum_congr rfl fun _ m => (mem_filter.mp m).2
  rw [total,sum_const,smul_eq_mul] at bound
  unfold V at bound
  rw [outer_completion] at bound
  omega

def FullFirst := ∀ {F : Family} {K : Line} (T : Order4 F K), Quad F K →
  (∀ M ∈ outer F K, ∀ N ∈ outer F K, M ≠ N → Disjoint M N) →
  (Anc F K).card = 8 → (T.R 0).card = 4 → Colorable F

theorem atEight (one : Need 1) (two : Need 2) (full : FullFirst)
    (mixed : Handles (3,2,2,1)) (flat : Handles (2,2,2,2))
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  rw [S.tally,outer_completion] at more
  have sep := separateCompletion dis
  apply of_completion
  obtain ⟨T⟩ := S.order
  by_cases high : 9 ≤ (Anc (completion Q) L).card
  · by_contra fail
    rcases (remaining T S fail sep high).2 with h|h
    · exact fail (discharge T S sep (shortCover one two T S (.inl h)))
    · exact fail (discharge T S sep (shortCover one two T S (.inr h)))
  have eq : (Anc (completion Q) L).card = 8 := by omega
  by_cases first : (T.R 0).card = 4
  · exact full T S sep eq first
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  rw [T.mass S] at eq
  rcases eightTypes _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
      (dec 2 3 (by decide)) eq with h|h|h|h|h|h|h|h
  · exact (first (congrArg Prod.fst h)).elim
  · exact (first (congrArg Prod.fst h)).elim
  · exact (first (congrArg Prod.fst h)).elim
  · exact (first (congrArg Prod.fst h)).elim
  · exact done3320 T S sep h
  · exact done3311 T S sep h
  · exact mixed T S sep h
  exact flat T S sep h
end EFL13M33Three.QuadNine.NineRows
