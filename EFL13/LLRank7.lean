module
public import EFL13.LLCopy2
@[expose] public section

/-!
# Rank seven: a complete linear space on thirteen points with a seven-point line

`rank7`: every complete linear space on `Fin 13` with a line of exactly seven points has a
proper line colouring with thirteen colours, for every number of lines. Route: zero matching
from `saturate` over the demand points; copy classes at the points of full outside degree
(none: no copies; one: `copy_small` or `copy_five`; two: `copy_two` with zero line `{s1, s2}`);
then `assemble`.
-/

open Finset

namespace LL

theorem rank7 (F : Finset (Finset (Fin 13)))
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, A.card = 7) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  have g : Space F := ⟨length, linear, complete⟩
  obtain ⟨L, hL, seven⟩ := anchor
  have six : (univ \ L).card = 6 := by
    rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, seven]
  have D0info : ∀ x ∈ D0 F L, x ∉ L ∧ 4 ≤ o F L x := by
    intro x hx
    obtain ⟨hxX, a, aL, hp, h6⟩ := mem_filter.1 hx
    have := r_le_two g six aL (mem_sdiff.1 hxX).2 hp
    exact ⟨(mem_sdiff.1 hxX).2, by omega⟩
  obtain ⟨M0, hM0G, hm, cover⟩ := saturate (univ \ L) six (Out2 F L)
    (fun e he => ⟨(mem_filter.1 he).2, fun y hy => mem_sdiff.2 ⟨mem_univ _,
      disjoint_left.1 (mem_filter.1 (mem_filter.1 he).1).2 hy⟩⟩)
    (D0 F L) (filter_subset _ _) (demand_le_four g hL six)
    (fun d hd => deg_three g six (D0info d hd).1 (D0info d hd).2)
  have hM0 : M0 ⊆ Out F L := fun N hN => (mem_filter.1 (hM0G hN)).1
  by_cases hneed : ∃ a ∈ L, ∃ x ∉ L, ({a, x} : Line) ∈ F ∧ 7 ≤ r F L a + o F L x
  swap
  · push Not at hneed
    exact assemble g hL six M0 hM0 hm cover ∅ (fun _ => 0) (empty_subset _)
      (disjoint_empty_left _) (by simp) (by simp)
      (fun a ha x hx hp h7 => absurd h7 (not_le.2 (hneed a ha x hx hp)))
  obtain ⟨a0, ha0, x0, hx0, hp0, h70⟩ := hneed
  obtain ⟨ha0PA, hx0S⟩ := need_two g six ha0 hx0 hp0 h70
  have Ssub : S F L ⊆ univ \ L := filter_subset _ _
  have Sle : (S F L).card ≤ 2 := by
    obtain ⟨M, N, MN, e⟩ := card_eq_two.1
      (show (thru (Anc F L) a0).card = 2 from (mem_filter.1 ha0PA).2)
    have hM : M ∈ thru (Anc F L) a0 := e ▸ mem_insert_self M {N}
    have hN : N ∈ thru (Anc F L) a0 := e ▸ mem_insert_of_mem (mem_singleton_self N)
    have dis : Disjoint (M \ L) (N \ L) := by
      rw [disjoint_left]
      intro y yM yN
      exact MN (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
        (show a0 ≠ y from fun h => (mem_sdiff.1 yM).2 (h ▸ ha0)) (mem_thru.1 hM).2
        (mem_sdiff.1 yM).1 (mem_thru.1 hN).2 (mem_sdiff.1 yN).1)
    have sub : (M \ L) ∪ (N \ L) ⊆ (univ \ L) \ S F L := by
      intro y hy
      have off : ∀ K ∈ thru (Anc F L) a0, y ∈ K \ L → y ∈ (univ \ L) \ S F L := by
        intro K hK hy
        exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩,
          fun hS => free_not_mem g six hS (mem_thru.1 hK).1 (mem_sdiff.1 hy).1⟩
      rcases mem_union.1 hy with h | h
      · exact off M hM h
      · exact off N hN h
    have := card_le_card sub
    rw [card_union_of_disjoint dis, card_sdiff_of_subset Ssub, six] at this
    have := (mem_filter.1 (mem_thru.1 hM).1).2.2.2
    have := (mem_filter.1 (mem_thru.1 hN).1).2.2.2
    omega
  have Spos : 0 < (S F L).card := card_pos.2 ⟨x0, hx0S⟩
  by_cases one : (S F L).card = 1
  · obtain ⟨s, hS⟩ := card_eq_one.1 one
    have hs : s ∈ S F L := hS ▸ mem_singleton_self s
    have hS1 : ∀ x ∈ S F L, x = s := fun x hx => mem_singleton.1 (hS ▸ hx)
    have sL := (mem_sdiff.1 (Ssub hs)).2
    have sD0 : s ∈ D0 F L := by
      rw [← hS1 x0 hx0S]
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx0⟩, a0, ha0, hp0, by omega⟩
    obtain ⟨N, hN, sN⟩ := cover s sD0
    have two := (mem_filter.1 (hM0G hN)).2
    obtain ⟨y0, hy0⟩ := card_eq_one.1 (show (N.erase s).card = 1 by
      rw [card_erase_of_mem sN, two])
    have y0N : y0 ∈ N.erase s := hy0 ▸ mem_singleton_self y0
    have eN : N = {s, y0} := by rw [← insert_erase sN, hy0]
    have hy0L : y0 ∉ L := disjoint_left.1 (mem_filter.1 (hM0 hN)).2 (mem_of_mem_erase y0N)
    have h0 : ({s, y0} : Line) ∈ M0 := eN ▸ hN
    have five := pa_le_five g hL six hs
    obtain ⟨K, κ, k1, k1', k2, k3, k4⟩ : ∃ K κ, CopyOK F L M0 K κ := by
      by_cases small : (PA F L).card ≤ 4
      · exact copy_small g hL six hs hS1 M0 hM0 hm h0 hy0L (ne_of_mem_erase y0N) small
      · exact copy_five g hL six hs hS1 M0 hM0 hm h0 hy0L (ne_of_mem_erase y0N) (by omega)
    exact assemble g hL six M0 hM0 hm cover K κ k1 k1' k2 k3 k4
  · obtain ⟨s1, s2, ne, hS⟩ := card_eq_two.1 (show (S F L).card = 2 by omega)
    have hs1 : s1 ∈ S F L := hS ▸ mem_insert_self s1 {s2}
    have hs2 : s2 ∈ S F L := hS ▸ mem_insert_of_mem (mem_singleton_self s2)
    have hS2 : ∀ x ∈ S F L, x = s1 ∨ x = s2 := by
      intro x hx; rw [hS] at hx; simpa using hx
    have hO := (mem_filter.1 (free_out2 g hL six hs1 (mem_sdiff.1 (Ssub hs2)).2
      (Ne.symm ne))).1
    obtain ⟨K, κ, k1, k1', k2, k3, k4⟩ := copy_two g hL six hs1 hs2 ne hS2
    refine assemble g hL six {{s1, s2}} (by simpa using hO) (by simp [IsMatch]) ?_ K κ
      k1 k1' k2 k3 k4
    intro x hx
    refine ⟨{s1, s2}, mem_singleton_self _, ?_⟩
    rcases demand_two g six hs1 hs2 ne hS2 x hx with rfl | rfl <;> simp

end LL

#check @LL.rank7
