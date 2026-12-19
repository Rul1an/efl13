module
public import EFL13.M33Three.QuadNinePinClose
public import EFL13.M33Three.QuadNinePins
public import EFL13.M33Three.QuadNineTwoCases
public import EFL13.M33Three.QuadNineNarrow
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Quad.elevenDirect (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 11 ≤ (Anc F L).card) : Colorable F := S.viaEleven pinRoots dis many

theorem elevenSeparated {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 11 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  rw [S.tally,outer_completion] at more
  exact of_completion (S.elevenDirect (separateCompletion dis) (by omega))

theorem Quad.fourteen (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 14 ≤ count F 3) : Colorable F := by
  have off : (↑(outer F L) : Set Line).PairwiseDisjoint id :=
    fun M m N n => dis M m N n
  have sub : (outer F L).biUnion id ⊆ outside L := by
    intro x h
    obtain ⟨M,m,k⟩ := mem_biUnion.mp h
    exact exteriorSub m k
  have bound := card_le_card sub
  rw [card_biUnion off,S.nine] at bound
  have total : (∑ M ∈ outer F L, (id M).card) = ∑ _M ∈ outer F L, 3 :=
    sum_congr rfl fun _ m => (mem_filter.mp m).2
  rw [total,sum_const,smul_eq_mul] at bound
  rw [S.tally] at many
  exact S.elevenDirect dis (by omega)

theorem fourteen {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 14 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  exact of_completion (S.fourteen (separateCompletion dis) (many.trans more))


theorem Quad.separatedLimit (S : Quad F L) (fail : ¬Colorable F) (dis : ¬Crossing F L) :
    count F 3 ≤ 13 ∧ (Anc F L).card ≤ 10 := by
  have apart : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N := by
    intro M m N n ne
    by_contra clash
    exact dis ⟨M,m,N,n,ne,clash⟩
  exact ⟨le_of_not_gt fun h => fail (S.fourteen apart h),
         le_of_not_gt fun h => fail (S.elevenDirect apart h)⟩
end EFL13M33Three.QuadNine
