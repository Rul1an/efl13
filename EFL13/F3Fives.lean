module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-! Four lines with at least five points do not fit on thirteen points. -/
namespace EFLF3
open Finset

/-- Bonferroni for pairwise almost disjoint sets: the union loses at most one point per pair. -/
theorem sum_card_le_union {α : Type*} [DecidableEq α] (T : Finset (Finset α))
    (linear : ∀ L ∈ T, ∀ M ∈ T, L ≠ M → (L ∩ M).card ≤ 1) :
    ∑ L ∈ T, L.card ≤ (T.biUnion id).card + T.card.choose 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert L T fresh ih =>
    have ih' := ih (fun A ha B hb => linear A (mem_insert_of_mem ha) B (mem_insert_of_mem hb))
    have meet : (L ∩ T.biUnion id).card ≤ T.card := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans ?_
      have each : ∀ M ∈ T, (L ∩ id M).card ≤ 1 := fun M hm =>
        linear L (mem_insert_self _ _) M (mem_insert_of_mem hm) (fun e => fresh (e ▸ hm))
      simpa using sum_le_sum each
    have u := card_union_add_card_inter L (T.biUnion id)
    have ch : (T.card + 1).choose 2 = T.card.choose 2 + T.card := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [sum_insert fresh, biUnion_insert, card_insert_of_notMem fresh, ch]
    simp only [id] at u ⊢
    omega

/-- On thirteen points a linear family has at most three lines with at least five points:
four of them would pairwise share at most one point and cover at least `20 - 6 = 14` points. -/
theorem four_fives_impossible (Q : Finset (Finset (Fin 13)))
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) :
    (Q.filter (fun L => 5 ≤ L.card)).card ≤ 3 := by
  by_contra! many
  obtain ⟨T, sub, four⟩ := exists_subset_card_eq (show 4 ≤ (Q.filter (fun L => 5 ≤ L.card)).card by omega)
  have b := sum_card_le_union T (fun L hl M hm => linear L (mem_filter.mp (sub hl)).1 M (mem_filter.mp (sub hm)).1)
  have lo : T.card * 5 ≤ ∑ L ∈ T, L.card := by
    simpa using sum_le_sum (fun L hl => (mem_filter.mp (sub hl)).2)
  have hi : (T.biUnion id).card ≤ 13 := by simpa using card_le_univ (T.biUnion id)
  rw [four] at b lo
  have : Nat.choose 4 2 = 6 := by decide
  omega

/-- In particular at most three lines have exactly five points. -/
theorem three_fives_max (Q : Finset (Finset (Fin 13)))
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) :
    (Q.filter (fun L => L.card = 5)).card ≤ 3 :=
  (card_le_card (fun _ hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.ge⟩)).trans
    (four_fives_impossible Q linear)

end EFLF3

