module
public import EFL13.M33Three.QuadNineRelax
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (doubleCount)
def Separated (Q : Family) (L : Line) :=
  ∀ M ∈ Q, M.card = 3 → Disjoint M L → ∀ N ∈ Q, N.card = 3 → Disjoint N L →
    M ≠ N → Disjoint M N

theorem separateCompletion (dis : Separated F L) :
    ∀ M ∈ outer (completion F) L, ∀ N ∈ outer (completion F) L, M ≠ N → Disjoint M N := by
  have old {M} (m : M ∈ outer (completion F) L) : M ∈ F ∧ M.card = 3 ∧ Disjoint M L := by
    obtain ⟨o,c⟩ := mem_filter.mp m
    obtain ⟨m,d⟩ := mem_filter.mp o
    rcases mem_union.mp m with h|h
    · exact ⟨h,c,d⟩
    · have := (mem_missing.mp h).1
      omega
  intro M h N k
  exact dis M (old h).1 (old h).2.1 (old h).2.2 N (old k).1 (old k).2.1 (old k).2.2

theorem rawRows {Q : Family} (g : Space (completion Q)) (hl : L ∈ Q) (four : L.card = 4)
    {x : Point} (hx : x ∈ L) : degree3 Q x ≤ r (completion Q) L x := by
  apply card_le_card
  intro M h
  obtain ⟨m,c,y⟩ := mem_filter.mp h
  have ne : M ≠ L := by intro e;rw [e] at c;omega
  have d := meet_le g (subset_completion Q hl) (subset_completion Q m) ne
  have eq := card_sdiff_add_card_inter M L
  exact mem_thru.mpr ⟨mem_filter.mpr ⟨subset_completion Q m,ne,
    fun k => disjoint_left.mp k y hx,by omega⟩,y⟩

theorem makeQuad {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 ≤ count Q 3) : Quad (completion Q) L := by
  refine ⟨⟨length_completion sz,linear_completion lin,covers_completion Q⟩,
    subset_completion Q hl,four,?_,many.trans (card_le_card ?_)⟩
  · intro M m ne
    rcases mem_union.mp m with old|new
    · exact cap M old ne
    · exact (mem_missing.mp new).1.le.trans (by decide)
  · intro M hm
    obtain ⟨m,c⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨subset_completion Q m,c⟩

theorem threeEach {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : ∀ x ∈ L, 3 ≤ degree3 Q x) (dis : Separated Q L) : Colorable Q := by
  have sum : (∑ x ∈ L, degree3 Q x) ≤ count Q 3 := by
    let T := Q.filter (fun M => M.card = 3)
    have eq (x) : degree3 Q x = deg T x := by
      unfold degree3 deg thru T
      rw [filter_filter]
    simp_rw [eq]
    calc
      _ = ∑ x ∈ L, ∑ M ∈ T, if x ∈ M then 1 else 0 := by simp [deg,thru]
      _ = ∑ M ∈ T, (L ∩ M).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro M _
        have h : L.filter (· ∈ M) = L ∩ M := by ext; simp
        rw [← sum_filter,h]
        simp
      _ ≤ ∑ _M ∈ T, 1 := by
        apply sum_le_sum
        intro M m
        obtain ⟨i,c⟩ := mem_filter.mp m
        have ne : L ≠ M := by intro e;rw [e] at four;omega
        exact lin L hl M i ne
      _ = count Q 3 := by simp [T,count]
  have low : (∑ _x ∈ L, 3) ≤ ∑ x ∈ L, degree3 Q x := sum_le_sum many
  rw [sum_const,four,smul_eq_mul] at low
  have S := makeQuad sz lin hl four cap (by omega)
  exact of_completion (S.disjointOuter
    (fun x hx => (many x hx).trans (rawRows S.g hl four hx)) (separateCompletion dis))

theorem Quad.largeRows (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 18 ≤ count F 3) : ∀ a ∈ L, 3 ≤ r F L a := by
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
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  intro x hx
  have b : (∑ y ∈ L.erase x, r F L y) ≤ ∑ _y ∈ L.erase x, 4 :=
    sum_le_sum fun y h => (S.row y (mem_erase.mp h).2).1
  rw [sum_const,card_erase_of_mem hx,S.four,smul_eq_mul] at b
  rw [← add_sum_erase L _ hx] at rows
  rw [S.tally] at many
  omega

theorem eighteen {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 18 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have ext := separateCompletion dis
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  exact of_completion (S.disjointOuter (S.largeRows ext (many.trans more)) ext)

end EFL13M33Three.QuadNine
