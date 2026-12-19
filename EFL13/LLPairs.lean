module
public import EFL13.LLCopy
@[expose] public section

/-!
# Two-line anchors when one point has full outside degree

Let `s` have full outside degree and `Y = X \ {s}` (five points). The anchored lines of the
anchors in `PA` (two lines each) lie over `Y` and cover distinct pairs of `Y`, so there are at
most five such anchors (`pa_le_five`). With exactly five, every pair of `Y` is the outside part
of one of these lines (`five_pairs`).
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

def PAL (F : Finset Line) (L : Line) : Finset Line := (PA F L).biUnion (thru (Anc F L))

theorem pal_card (g : Space F) (hL : L ∈ F) : (PAL F L).card = 2 * (PA F L).card := by
  unfold PAL
  rw [card_biUnion]
  · have h2 : ∀ a ∈ PA F L, (thru (Anc F L) a).card = 2 := fun a ha => (mem_filter.1 ha).2
    rw [sum_congr rfl h2]
    simp [mul_comm]
  · intro a ha b hb ne
    rw [Function.onFun, disjoint_left]
    intro M hMa hMb
    exact ne (anchor_unique g hL (mem_thru.1 hMa).1 (mem_filter.1 ha).1 (mem_filter.1 hb).1
      (mem_thru.1 hMa).2 (mem_thru.1 hMb).2)

theorem pal_mem {M : Line} (hM : M ∈ PAL F L) : M ∈ Anc F L := by
  obtain ⟨a, -, hMa⟩ := mem_biUnion.1 hM
  exact (mem_thru.1 hMa).1

theorem pal_sub (g : Space F) (six : (univ \ L).card = 6) {s : P} (hs : s ∈ S F L) {M : Line}
    (hM : M ∈ PAL F L) : M \ L ⊆ (univ \ L).erase s := by
  intro y hy
  refine mem_erase.2 ⟨fun e => free_not_mem g six hs (pal_mem hM) (e ▸ (mem_sdiff.1 hy).1),
    mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩⟩

theorem choose_ge {n : ℕ} (h : 2 ≤ n) : 1 ≤ n.choose 2 := Nat.choose_pos h

theorem choose_three {n : ℕ} (h : 3 ≤ n) : 3 ≤ n.choose 2 := by
  have := Nat.choose_le_choose 2 h
  simpa using this

/-- The pairs covered by the lines of `PAL` are distinct pairs of `Y`. -/
theorem pal_pairs (g : Space F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) :
    ∑ M ∈ PAL F L, ((M \ L).card).choose 2 ≤ 10 ∧
      (PAL F L).biUnion (fun M => (M \ L).powersetCard 2) ⊆ ((univ \ L).erase s).powersetCard 2 ∧
      ((PAL F L).biUnion (fun M => (M \ L).powersetCard 2)).card =
        ∑ M ∈ PAL F L, ((M \ L).card).choose 2 := by
  have pd : ((PAL F L : Finset Line) : Set Line).PairwiseDisjoint
      (fun M => (M \ L).powersetCard 2) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro q hqM hqN
    obtain ⟨qM, q2⟩ := mem_powersetCard.1 hqM
    have qN := (mem_powersetCard.1 hqN).1
    obtain ⟨u, v, uv, rfl⟩ := card_eq_two.1 q2
    have uM := (mem_sdiff.1 (qM (mem_insert_self u {v}))).1
    have vM := (mem_sdiff.1 (qM (mem_insert_of_mem (mem_singleton_self v)))).1
    have uN := (mem_sdiff.1 (qN (mem_insert_self u {v}))).1
    have vN := (mem_sdiff.1 (qN (mem_insert_of_mem (mem_singleton_self v)))).1
    exact ne (g.eq (mem_filter.1 (pal_mem hM)).1 (mem_filter.1 (pal_mem hN)).1 uv uM vM uN vN)
  have sub : (PAL F L).biUnion (fun M => (M \ L).powersetCard 2) ⊆
      ((univ \ L).erase s).powersetCard 2 := by
    intro q hq
    obtain ⟨M, hM, hq⟩ := mem_biUnion.1 hq
    obtain ⟨qM, q2⟩ := mem_powersetCard.1 hq
    exact mem_powersetCard.2 ⟨qM.trans (pal_sub g six hs hM), q2⟩
  have eq : ((PAL F L).biUnion (fun M => (M \ L).powersetCard 2)).card =
      ∑ M ∈ PAL F L, ((M \ L).card).choose 2 := by
    rw [card_biUnion pd]
    exact sum_congr rfl (fun M _ => card_powersetCard 2 _)
  have hs' : s ∈ univ \ L := (mem_filter.1 hs).1
  have c10 : (((univ \ L).erase s).powersetCard 2).card = 10 := by
    rw [card_powersetCard, card_erase_of_mem hs', six]; rfl
  refine ⟨?_, sub, eq⟩
  rw [← eq, ← c10]
  exact card_le_card sub

theorem pa_le_five (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) : (PA F L).card ≤ 5 := by
  obtain ⟨h10, -, -⟩ := pal_pairs g six hs
  have low := card_nsmul_le_sum (PAL F L) (fun M => ((M \ L).card).choose 2) 1
    (fun M hM => choose_ge (mem_filter.1 (pal_mem hM)).2.2.2)
  rw [pal_card g hL] at low
  simp at low
  omega

theorem five_pairs (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) (five : (PA F L).card = 5) {u v : P} (hu : u ∈ (univ \ L).erase s)
    (hv : v ∈ (univ \ L).erase s) (uv : u ≠ v) :
    ∃ M ∈ PAL F L, M \ L = {u, v} := by
  classical
  obtain ⟨h10, sub, eq⟩ := pal_pairs g six hs
  have c10 : (((univ \ L).erase s).powersetCard 2).card = 10 := by
    rw [card_powersetCard, card_erase_of_mem (mem_filter.1 hs).1, six]; rfl
  have hcard : (PAL F L).card = 10 := by rw [pal_card g hL, five]
  have each : ∀ M ∈ PAL F L, ((M \ L).card).choose 2 = 1 := by
    intro M hM
    have low := card_nsmul_le_sum ((PAL F L).erase M) (fun N => ((N \ L).card).choose 2) 1
      (fun N hN => choose_ge (mem_filter.1 (pal_mem (mem_of_mem_erase hN))).2.2.2)
    rw [card_erase_of_mem hM, hcard] at low
    simp at low
    rw [← add_sum_erase _ _ hM] at h10
    have := choose_ge (mem_filter.1 (pal_mem hM)).2.2.2
    omega
  have full : (PAL F L).biUnion (fun M => (M \ L).powersetCard 2) =
      ((univ \ L).erase s).powersetCard 2 := by
    apply eq_of_subset_of_card_le sub
    rw [eq, c10, sum_congr rfl each]
    simp [hcard]
  have hq : ({u, v} : Finset P) ∈ ((univ \ L).erase s).powersetCard 2 := by
    refine mem_powersetCard.2 ⟨?_, card_pair uv⟩
    intro z hz; rcases mem_insert.1 hz with hz | hz
    · rw [hz]; exact hu
    · rw [mem_singleton.1 hz]; exact hv
  rw [← full] at hq
  obtain ⟨M, hM, hq⟩ := mem_biUnion.1 hq
  refine ⟨M, hM, (eq_of_subset_of_card_le (mem_powersetCard.1 hq).1 ?_).symm⟩
  rw [card_pair uv]
  have e := each M hM
  have two := (mem_filter.1 (pal_mem hM)).2.2.2
  by_contra c
  have := choose_three (show 3 ≤ (M \ L).card by omega)
  omega

end LL

