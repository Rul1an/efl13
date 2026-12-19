module
public import EFL13.M33Three.ReciprocalTwoBatchGapTriples
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {T : Family} {R : Rows4}

theorem gapFloorSix (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 6)
    (v : ValidRows T R) (full : MaximalRows T R) {i : Fin 4} (a : (R i).card ≤ 1) :
    (R i).card = 1 ∧ ∀ x ∈ gapSet R i, 2 ≤ degreeAt T x := by
  have n := gapSize v i
  have both : ∀ x ∈ gapSet R i, 2 ≤ degreeAt T x := by
    intro x m
    have bound := starCost tri v full m (show gapSet R i ⊆ firstNine from sdiff_subset)
      {i} (by simpa only [mem_singleton,forall_eq] using (mem_sdiff.mp m).2)
      (fun y u => ⟨i,mem_singleton_self _,(mem_sdiff.mp u).2⟩)
    rw [card_singleton] at bound
    omega
  refine ⟨?_,both⟩
  by_contra diff
  have high : ∀ x ∈ gapSet R i, 3 ≤ degreeAt T x := by
    intro x m
    have bound := starCost tri v full m (show gapSet R i ⊆ firstNine from sdiff_subset)
      {i} (by simpa only [mem_singleton,forall_eq] using (mem_sdiff.mp m).2)
      (fun y u => ⟨i,mem_singleton_self _,(mem_sdiff.mp u).2⟩)
    rw [card_singleton] at bound
    omega
  have bound := (sum_le_sum high).trans (degreeLimit tri _)
  rw [sum_const,smul_eq_mul] at bound
  omega

theorem nestedSix (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 6)
    (v : ValidRows T R) (full : MaximalRows T R) {i j : Fin 4}
    (a : (R i).card = 1) (b : (R j).card ≤ 2) :
    gapSet R j ⊆ gapSet R i := by
  have ca : (gapSet R i).card = 7 := by rw [gapSize v,a]
  have cb := gapSize v j
  have twice := (gapFloorSix tri few v full a.le).2
  by_contra diff
  have ne : i ≠ j := by rintro rfl; exact diff Subset.rfl
  let Y := gapSet R i ∪ gapSet R j
  let D := gapSet R i ∩ gapSet R j
  have total : Y.card + D.card = 7 + (gapSet R j).card := by
    rw [show Y.card + D.card = _ from card_union_add_card_inter (gapSet R i) (gapSet R j),ca]
  have small : gapSet R i ⊆ Y := subset_union_left
  have big : 8 ≤ Y.card := by
    have strict : gapSet R i ≠ Y := by
      intro eq
      have sub : gapSet R j ⊆ Y := subset_union_right
      exact diff (eq.symm ▸ sub)
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨small,strict⟩)
    omega
  have used : Y ⊆ support T := union_subset
    (shortCovered v full (by omega : (R i).card ≤ 2)) (shortCovered v full b)
  have inside : Y ⊆ firstNine := union_subset sdiff_subset sdiff_subset
  have three : ∀ x ∈ D, 3 ≤ degreeAt T x := by
    intro x m
    obtain ⟨l,r⟩ := mem_inter.mp m
    have bound := starCost tri v full (small l) inside {i,j}
      (by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact (mem_sdiff.mp l).2
        exact (mem_sdiff.mp r).2)
      (by
        intro y my
        rcases mem_union.mp my with u|u
        · exact ⟨i,by simp,(mem_sdiff.mp u).2⟩
        exact ⟨j,by simp,(mem_sdiff.mp u).2⟩)
    rw [card_pair ne] at bound
    omega
  have cut {A : LL.Line} (sub : A ⊆ Y) : Y.filter (fun x => x ∈ A) = A := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun m => ⟨sub m,m⟩⟩
  have h : ∑ x ∈ Y, (1 + (if x ∈ gapSet R i then 1 else 0) +
      (if x ∈ D then 1 else 0) : ℕ) ≤ ∑ x ∈ Y, degreeAt T x := by
    apply sum_le_sum
    intro x m
    by_cases hd : x ∈ D
    · have := three x hd
      split_ifs <;> omega
    rw [ite_eq_right hd,add_zero]
    split
    · exact twice x (by assumption)
    · obtain ⟨L,l,hx⟩ := mem_biUnion.mp (used m)
      exact card_pos.mpr ⟨L,mem_filter.mpr ⟨l,hx⟩⟩
  have inc : D ⊆ Y := inter_subset_left.trans small
  rw [sum_add_distrib,sum_add_distrib,← Finset.card_filter,← Finset.card_filter,
    cut small,cut inc,sum_const,smul_eq_mul,mul_one] at h
  have limit := h.trans (degreeLimit tri Y)
  omega
end EFL13M33Three.QuadNine.Mono39
