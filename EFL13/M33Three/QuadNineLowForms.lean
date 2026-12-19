module
public import EFL13.M33Three.QuadNineNineSplit
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F Q : Family} {L : Line}

/-- Nonincreasing row lengths with five, six or seven anchored triples. -/
def lowForms : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4,1,0,0),(3,2,0,0),(3,1,1,0),(2,2,1,0),(2,1,1,1),
   (4,2,0,0),(4,1,1,0),(3,3,0,0),(3,2,1,0),(3,1,1,1),(2,2,2,0),(2,2,1,1),
   (4,3,0,0),(4,2,1,0),(4,1,1,1),(3,3,1,0),(3,2,2,0),(3,2,1,1),(2,2,2,1)]

theorem lowTypes (a b c d : ℕ) (u : a ≤ 4) (v : b ≤ a) (w : c ≤ b) (x : d ≤ c)
    (lo : 5 ≤ a+b+c+d) (hi : a+b+c+d ≤ 7) : (a,b,c,d) ∈ lowForms := by
  have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    simp [lowForms,Prod.mk.injEq] <;> omega

theorem lowExact : lowForms.length = 19 ∧ lowForms.Nodup ∧
    ∀ q ∈ lowForms, q.1 ≤ 4 ∧ q.2.1 ≤ q.1 ∧ q.2.2.1 ≤ q.2.1 ∧ q.2.2.2 ≤ q.2.2.1 ∧
      5 ≤ q.1 + q.2.1 + q.2.2.1 + q.2.2.2 ∧ q.1 + q.2.1 + q.2.2.1 + q.2.2.2 ≤ 7 := by
  decide +kernel

theorem lowHandles
    (h4100 : Handles (4,1,0,0)) (h3200 : Handles (3,2,0,0))
    (h3110 : Handles (3,1,1,0)) (h2210 : Handles (2,2,1,0)) (h2111 : Handles (2,1,1,1))
    (h4200 : Handles (4,2,0,0)) (h4110 : Handles (4,1,1,0))
    (h3300 : Handles (3,3,0,0)) (h3210 : Handles (3,2,1,0)) (h3111 : Handles (3,1,1,1))
    (h2220 : Handles (2,2,2,0)) (h2211 : Handles (2,2,1,1))
    (h4300 : Handles (4,3,0,0)) (h4210 : Handles (4,2,1,0))
    (h4111 : Handles (4,1,1,1)) (h3310 : Handles (3,3,1,0))
    (h3220 : Handles (3,2,2,0)) (h3211 : Handles (3,2,1,1)) (h2221 : Handles (2,2,2,1)) :
    ∀ q ∈ lowForms, Handles q := by
  simp only [lowForms,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  exact ⟨h4100,h3200,h3110,h2210,h2111,h4200,h4110,h3300,h3210,h3111,h2220,h2211,
    h4300,h4210,h4111,h3310,h3220,h3211,h2221⟩

theorem lowOuter (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N) :
    (outer F L).card ≤ 3 := by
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
  omega

/-- Adding missing pairs preserves the exact number of triples. -/
theorem lowTally (S : Quad (completion Q) L) :
    count Q 3 = (Anc (completion Q) L).card + (outer Q L).card := by
  have eq : count Q 3 = count (completion Q) 3 := by
    unfold count
    apply congrArg Finset.card
    apply Subset.antisymm (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,sz⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,sz⟩
    have := (mem_missing.mp new).1
    omega
  rw [eq,S.tally,outer_completion]

theorem lowSplit (S : Quad (completion Q) L) (dis : Separated Q L)
    (many : 8 ≤ count Q 3) (T : Order4 (completion Q) L) :
    8 + (outer Q L).card ≤ count Q 3 ∨
    (count Q 3 ≤ 10 ∧ 5 ≤ (Anc (completion Q) L).card ∧
      (Anc (completion Q) L).card ≤ 7 ∧ T.form ∈ lowForms) := by
  by_cases high : 8 + (outer Q L).card ≤ count Q 3
  · exact .inl high
  have out := lowOuter S (separateCompletion dis)
  rw [outer_completion] at out
  have tally := lowTally S
  refine .inr ⟨by omega,by omega,by omega,?_⟩
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  rw [T.mass S] at tally
  exact lowTypes _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
    (dec 2 3 (by decide)) (by omega) (by omega)

theorem elevenFromHigh (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 11 ≤ count Q 3) (dis : Separated Q L)
    (high : 8 + (outer Q L).card ≤ count Q 3 → Colorable Q) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have out := lowOuter S (separateCompletion dis)
  rw [outer_completion] at out
  exact high (by omega)

theorem eightFromLow (cover : ∀ q ∈ lowForms, Handles q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 ≤ count Q 3) (dis : Separated Q L)
    (high : 8 + (outer Q L).card ≤ count Q 3 → Colorable Q) : Colorable Q := by
  have S := makeQuad sz lin hl four cap many
  obtain ⟨T⟩ := S.order
  rcases lowSplit S dis many T with h|⟨_,_,_,m⟩
  · exact high h
  exact of_completion (cover T.form m T S (separateCompletion dis) rfl)

end EFL13M33Three.QuadNine.NineRows
