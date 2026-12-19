module
public import EFL13.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace EFL13Geometry
open Finset

/-- Count ordered pairs from the anchor to its complement.  A different
line meeting the anchor has exactly one anchor point, and hence contributes
at most its size minus one. -/
theorem anchor_capacity {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A : Line} (ha : A ∈ Q) :
    A.card * (13 - A.card) + (A.card - 1) ≤ ∑ L ∈ Q, (L.card - 1) := by
  classical
  let rect (L : Line) := (L ∩ A) ×ˢ (L \ A)
  have incl : A ×ˢ (univ \ A) ⊆ (Q.erase A).biUnion rect := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hya := (mem_sdiff.mp hy).2
    obtain ⟨L, hl, hxl, hyl⟩ := cover x y (fun e => hya (e ▸ hx))
    have hne : L ≠ A := fun e => hya (e ▸ hyl)
    exact mem_biUnion.mpr ⟨L, mem_erase.mpr ⟨hne,hl⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨hxl,hx⟩,mem_sdiff.mpr ⟨hyl,hya⟩⟩⟩
  have one (L) (hl : L ∈ Q.erase A) : (rect L).card ≤ L.card - 1 := by
    obtain ⟨hne, hL⟩ := mem_erase.mp hl
    have small := linear L hL A ha hne
    have sum := card_sdiff_add_card_inter L A
    by_cases zero : (L ∩ A).card = 0
    · simp [rect, card_product, zero]
    · have h : (L ∩ A).card = 1 := by omega
      simp only [rect,card_product,h,one_mul]; omega
  have bound := (card_le_card incl).trans (card_biUnion_le)
  have b := bound.trans (sum_le_sum one)
  rw [card_product, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at b
  rw [← sum_erase_add _ _ ha]
  omega

/-- The arithmetic form for the sparse branch with maximum line length five. -/
theorem five_capacity {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (five : ∃ A ∈ Q, A.card = 5) :
    44 ≤ Q.card + count Q 3 + 2 * count Q 4 + 3 * count Q 5 := by
  obtain ⟨A,ha,hA⟩ := five
  have bound := anchor_capacity linear cover ha
  rw [hA] at bound
  have e : ∀ L ∈ Q, L.card - 1 = 1 + (if L.card = 3 then 1 else 0) +
      (if L.card = 4 then 2 else 0) + (if L.card = 5 then 3 else 0) := by
    intro L hL
    have lo := size L hL
    have hi := cap L hL
    interval_cases L.card <;> decide
  rw [sum_congr rfl e] at bound
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count,
    mul_comm 2, mul_comm 3] at *
  omega

end EFL13Geometry
