module
public import EFL13.LLAssemble
@[expose] public section

/-!
# Points of full outside degree, colour labels and copy classes

* `S F L`: outside points on five outside lines. Such a point lies on no anchored line, and the
  line to any other outside point is an outside 2-line (`free_out2`).
* `col L j y`: injective nonzero colour labels `6 j + 1 + rank y` for `j ≤ 1` and `y ∉ L`.
* `classes`: pairwise disjoint classes of pairwise disjoint lines with distinct nonzero colours
  give a proper partial colouring `κ`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

def S (F : Finset Line) (L : Line) : Finset P := (univ \ L).filter (fun x => o F L x = 5)

theorem free_two (g : Space F) (six : (univ \ L).card = 6) {s : P} (hs : s ∉ L)
    (ho : o F L s = 5) : ∀ M ∈ thru (Out F L) s, M.card = 2 := by
  intro M hM
  have bound := erase_sum g six hs
  have sM := (mem_thru.1 hM).2
  have one : ∀ N ∈ thru (Out F L) s, 1 ≤ (N.erase s).card := by
    intro N hN
    have := g.size N (mem_filter.1 (mem_thru.1 hN).1).1
    rw [card_erase_of_mem (mem_thru.1 hN).2]; omega
  rw [← add_sum_erase _ _ hM] at bound
  have rest := card_nsmul_le_sum ((thru (Out F L) s).erase M) (fun N => (N.erase s).card) 1
    (fun N hN => one N (mem_of_mem_erase hN))
  rw [card_erase_of_mem hM] at rest
  have hc : (thru (Out F L) s).card = 5 := ho
  have := g.size M (mem_filter.1 (mem_thru.1 hM).1).1
  rw [card_erase_of_mem sM] at bound
  simp at rest
  omega

theorem free_out2 (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s y : P}
    (hs : s ∈ S F L) (hy : y ∉ L) (ys : y ≠ s) : ({s, y} : Line) ∈ Out2 F L := by
  obtain ⟨hsX, ho⟩ := mem_filter.1 hs
  have sL := (mem_sdiff.1 hsX).2
  obtain ⟨M, hM, sM, yM⟩ := g.complete s y ys.symm
  have dis : Disjoint M L := by
    rw [disjoint_left]
    intro a aM aL
    rcases pair_or_anc g hL aL sL with h | ⟨N, hN, aN, sN⟩
    · have := g.eq hM h (show a ≠ s from fun e => sL (e ▸ aL)) aM sM (by simp) (by simp)
      rw [this] at yM
      rcases mem_insert.1 yM with e | e
      · exact hy (e ▸ aL)
      · exact ys (mem_singleton.1 e)
    · exact no_anc g six sL ho N hN sN
  have hO : M ∈ Out F L := mem_filter.2 ⟨hM, dis⟩
  have two := free_two g six sL ho M (mem_thru.2 ⟨hO, sM⟩)
  have eq : M = {s, y} := (eq_of_subset_of_card_le (by
    intro z hz; rcases mem_insert.1 hz with hz | hz
    · rw [hz]; exact sM
    · rw [mem_singleton.1 hz]; exact yM) (by rw [two, card_pair ys.symm])).symm
  rw [← eq]
  exact mem_filter.2 ⟨hO, two⟩

def rank (L : Line) (y : P) : ℕ := ((univ \ L).filter (· < y)).card

theorem rank_lt (six : (univ \ L).card = 6) {y : P} (hy : y ∉ L) : rank L y < 6 := by
  unfold rank
  rw [← six]
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h (mem_sdiff.2 ⟨mem_univ y, hy⟩)
  exact lt_irrefl y (mem_filter.1 this).2

theorem rank_mono {y y' : P} (hy : y ∉ L) (lt : y < y') : rank L y < rank L y' := by
  unfold rank
  apply card_lt_card
  refine ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, lt_trans (mem_filter.1 hz).2 lt⟩,
    fun h => ?_⟩
  have := h (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ y, hy⟩, lt⟩)
  exact lt_irrefl y (mem_filter.1 this).2

theorem rank_inj {y y' : P} (hy : y ∉ L) (hy' : y' ∉ L) (h : rank L y = rank L y') : y = y' := by
  rcases lt_trichotomy y y' with lt | eq | gt
  · exact absurd h (rank_mono hy lt).ne
  · exact eq
  · exact absurd h.symm (rank_mono hy' gt).ne

def col (L : Line) (j : ℕ) (y : P) : Fin 13 :=
  ⟨(6 * j + 1 + rank L y) % 13, Nat.mod_lt _ (by omega)⟩

theorem col_val (six : (univ \ L).card = 6) {j : ℕ} (hj : j ≤ 1) {y : P} (hy : y ∉ L) :
    (col L j y).val = 6 * j + 1 + rank L y := by
  have := rank_lt six hy
  show (6 * j + 1 + rank L y) % 13 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem col_ne_zero (six : (univ \ L).card = 6) {j : ℕ} (hj : j ≤ 1) {y : P} (hy : y ∉ L) :
    col L j y ≠ 0 := by
  intro h
  have := col_val six hj hy
  rw [h] at this
  simp at this
  omega

theorem col_inj (six : (univ \ L).card = 6) {j j' : ℕ} (hj : j ≤ 1) (hj' : j' ≤ 1) {y y' : P}
    (hy : y ∉ L) (hy' : y' ∉ L) (h : col L j y = col L j' y') : j = j' ∧ y = y' := by
  have e := congrArg Fin.val h
  rw [col_val six hj hy, col_val six hj' hy'] at e
  have r1 := rank_lt six hy
  have r2 := rank_lt six hy'
  have jj : j = j' := by omega
  exact ⟨jj, rank_inj hy hy' (by subst jj; omega)⟩

/-- Disjoint classes of pairwise disjoint lines with distinct nonzero colours. -/
theorem classes {ι : Type*} [DecidableEq ι] (I : Finset ι) (cls : ι → Finset Line)
    (c : ι → Fin 13) (cinj : ∀ i ∈ I, ∀ j ∈ I, c i = c j → i = j) (c0 : ∀ i ∈ I, c i ≠ 0)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (cls i) (cls j))
    (inner : ∀ i ∈ I, ∀ M ∈ cls i, ∀ N ∈ cls i, M ≠ N → Disjoint M N) :
    ∃ κ : Line → Fin 13, (∀ i ∈ I, ∀ M ∈ cls i, κ M = c i) ∧
      (∀ M ∈ I.biUnion cls, κ M ≠ 0) ∧
      (∀ M ∈ I.biUnion cls, ∀ N ∈ I.biUnion cls, Conf M N → κ M ≠ κ N) := by
  classical
  let κ : Line → Fin 13 := fun M => if h : ∃ i ∈ I, M ∈ cls i then c h.choose else 0
  have hκ : ∀ i ∈ I, ∀ M ∈ cls i, κ M = c i := by
    intro i hi M hM
    have h : ∃ i ∈ I, M ∈ cls i := ⟨i, hi, hM⟩
    simp only [κ, h, ↓reduceDIte]
    obtain ⟨hj, hMj⟩ := h.choose_spec
    by_contra ne
    exact disjoint_left.1 (disj _ hj i hi (fun e => ne (e ▸ rfl))) hMj hM
  refine ⟨κ, hκ, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, hi, hMi⟩ := mem_biUnion.1 hM
    rw [hκ i hi M hMi]; exact c0 i hi
  · intro M hM N hN hc e
    obtain ⟨i, hi, hMi⟩ := mem_biUnion.1 hM
    obtain ⟨j, hj, hNj⟩ := mem_biUnion.1 hN
    rw [hκ i hi M hMi, hκ j hj N hNj] at e
    have ij := cinj i hi j hj e
    subst ij
    exact hc.2 (inner i hi M hMi N hNj hc.1)

end LL

