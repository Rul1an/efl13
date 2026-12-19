module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import EFL13.Geometry
public import EFL13.PairColour
@[expose] public section

namespace EFLPairs.Exact13
open Finset
open EFL13Geometry (Linear Covers pair_count)

def excess (L : Line 13) : ℕ := L.card.choose 2 - 1

theorem excess_count (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (lin : Linear F) (cover : Covers F) :
    (∑ L ∈ F, excess L) + F.card = 78 := by
  calc
    _ = (∑ L ∈ F, excess L) + ∑ _L ∈ F, 1 := by simp
    _ = ∑ L ∈ F, (excess L + 1) := (sum_add_distrib).symm
    _ = ∑ L ∈ F, L.card.choose 2 := by
      apply sum_congr rfl
      intro L hl
      apply Nat.sub_add_cancel
      exact Nat.choose_le_choose 2 (size L hl)
    _ = 78 := pair_count F lin cover

private theorem cost_three {L : Line 13} (h : 3 ≤ L.card) : 2 ≤ excess L := by
  have v := Nat.choose_le_choose 2 h
  change 3 ≤ L.card.choose 2 at v
  unfold excess
  omega

private theorem cost_four {L : Line 13} (h : 4 ≤ L.card) : 5 ≤ excess L := by
  have v := Nat.choose_le_choose 2 h
  change 6 ≤ L.card.choose 2 at v
  unfold excess
  omega

private theorem two_cost {F : Family 13} {A B : Line 13} (ha : A ∈ F) (hb : B ∈ F)
    (hne : A ≠ B) : excess A + excess B ≤ ∑ L ∈ F, excess L := by
  have sub : ({A,B} : Family 13) ⊆ F := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := excess) sub (by intros; omega)
  simpa [hne] using h

/-- At the maximum line count every term in the genuine geometric pair count is one. -/
theorem pairs_at_78 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (cover : Covers F) (count : F.card = 78) : ∀ L ∈ F, L.card = 2 := by
  intro L hl
  have total := excess_count F size lin cover
  have cost : excess L ≤ ∑ a ∈ F, excess a := single_le_sum (f := excess) (by intros; omega) hl
  have low := size L hl
  by_contra h
  have := cost_three (L := L) (by omega)
  omega

theorem colour_at_78 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (cover : Covers F) (count : F.card = 78) : Proper F (sumLabel (Equiv.refl _)) :=
  pairs_coloured F (pairs_at_78 F size lin cover count)

private theorem from_anchor {F : Family 13} (size : ∀ L ∈ F, 2 ≤ L.card)
    (lin : Linear F) {A : Line 13} (ha : A ∈ F)
    (others : ∀ L ∈ F, L ≠ A → L.card = 2) : ∃ c, Proper F c := by
  have pos := size A ha
  exact one_anchor_coloured F A (card_pos.mp (by omega)) others
    (fun L hl ne => lin A ha L hl ne.symm)

/-- Four or fewer units below the boundary requires care: this lemma uses a strict bound of four. -/
theorem colour_from_75 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (cover : Covers F) (count : 75 ≤ F.card) : ∃ c, Proper F c := by
  by_cases allsmall : ∀ L ∈ F, L.card = 2
  · exact ⟨_,pairs_coloured F allsmall⟩
  push Not at allsmall
  obtain ⟨A,ha,diff⟩ := allsmall
  have hA := size A ha
  have cA := cost_three (L := A) (by omega)
  have total := excess_count F size lin cover
  apply from_anchor size lin ha
  intro L hl different
  have hL := size L hl
  by_contra h
  have cL := cost_three (L := L) (by omega)
  have bound := two_cost hl ha different
  omega

/-- A deficit of five is odd. Pairs and triples alone always give an even deficit. -/
theorem colour_at_73 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (cover : Covers F) (count : F.card = 73) : ∃ c, Proper F c := by
  have total := excess_count F size lin cover
  obtain ⟨A,ha,big⟩ : ∃ A ∈ F, 4 ≤ A.card := by
    by_contra! h
    have eq : (∑ L ∈ F, excess L) = ∑ L ∈ F, 2 * (if L.card = 3 then 1 else 0) := by
      apply sum_congr rfl
      intro L hl
      have low := size L hl
      have high := h L hl
      rcases (show L.card=2 ∨ L.card=3 by omega) with two | three
      · rw [excess,two]; decide
      · rw [excess,three]; decide
    rw [← mul_sum] at eq
    omega
  apply from_anchor size lin ha
  intro L hl different
  have hL := size L hl
  by_contra h
  have cL := cost_three (L := L) (by omega)
  have cA := cost_four big
  have bound := two_cost hl ha different
  omega

end EFLPairs.Exact13
