module
public import EFL13.ThreeFives25.Graph
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace EFLM32Low
open Finset EFL13Geometry EFLThreeFivesM25

def hubs (P : Family) : Line := univ.filter (fun x => deg P x = 4)
def internal (G : Family) (B : Line) : Family := G.filter (· ⊆ B)

theorem mem_hubs {P : Family} {x : Fin 13} : x ∈ hubs P ↔ deg P x = 4 := by
  simp [hubs]

theorem internal_card {G : Family} (gp : PairGraph G) (B : Line) :
    (internal G B).card ≤ B.card.choose 2 := by
  rw [← card_powersetCard]
  exact card_le_card (fun L l => mem_powersetCard.mpr ⟨(mem_filter.mp l).2,gp L (mem_filter.mp l).1⟩)

private theorem partial_incidence (P : Family) (B : Line) :
    (∑ x ∈ B, deg P x) = ∑ L ∈ P, (B ∩ L).card := by
  have indicator (x : Fin 13) : deg P x = ∑ L ∈ P, (if x ∈ L then 1 else 0) := by
    rw [← sum_filter]
    simp [deg,incident]
  rw [sum_congr rfl (fun x _ => indicator x),sum_comm]
  apply sum_congr rfl
  intro L l
  rw [← sum_filter,filter_mem_eq_inter]
  simp

/-- Nine edges allow at most three degree-four vertices. -/
theorem hub_bound {P : Family} (gp : PairGraph P) (few : P.card ≤ 9) :
    (hubs P).card ≤ 3 := by
  let B := hubs P
  have cnt : (∑ x ∈ B, deg P x) = 4 * B.card := by
    rw [sum_congr rfl (fun x h => mem_hubs.mp h),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have budget := partial_incidence P B
  rw [cnt] at budget
  have per (L : Line) (l : L ∈ P) : (B ∩ L).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (gp L l).le
  have all := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at all
  have fewB : B.card ≤ 4 := by omega
  have weighted (L : Line) (l : L ∈ P) :
      (B ∩ L).card ≤ 1 + (if L ⊆ B then 1 else 0) := by
    split_ifs with h
    · exact per L l
    · by_contra! p
      have u := gp L l
      have eq : B ∩ L = L := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact h (inter_eq_right.mp eq)
  have bd := sum_le_sum weighted
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at bd
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at bd
  change _ ≤ P.card + (internal P B).card at bd
  have ub := internal_card gp B
  change B.card ≤ 3
  by_contra! large
  have cb : B.card = 4 := by omega
  rw [cb] at ub
  have ub' : (internal P B).card ≤ 6 := ub
  omega

end EFLM32Low
