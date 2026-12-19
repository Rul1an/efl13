module
public import EFL13.M33Three.LeafPadBalance
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

structure Plan (Q : Family) (D : Finset C) : Prop where
  two : (weak Q).card = D.card + 2
  few : D.card ≤ 3
  three : (Dᶜ.card + 2) ≤ (high Q).card
  total : 10 ≤ (weak Q).card + (high Q).card

theorem plan (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (t : count Q 3 = 11) :
    ∃ D, Plan Q D := by
  have limit := twoMax sep t
  have total : ∑ x : P, degree Q x = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have eq (x : P) (_ : x ∈ univ) : degree Q x + 2 * (if x = p then 1 else 0) =
      2 + (if degree Q x = 3 then 1 else 0) + 2 * (if degree Q x = 4 then 1 else 0) := by
    have := top x
    by_cases h : x = p
    · subst x; simp [zero]
    have := low x h
    rw [ite_eq_right h]
    split_ifs <;> omega
  have one : ∑ x : P, (if x = p then 1 else 0 : ℕ) = 1 := by simp
  have more := sum_congr (s₁:=univ) rfl eq
  rw [sum_add_distrib,total,← mul_sum,one,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at more
  rw [← card_filter,← card_filter] at more
  change 33 + 2 * 1 = 13 * 2 + (high Q).card + 2 * (centres Q).card at more
  have eq' (x : P) (_ : x ∈ univ) : (1 : ℕ) =
      (if x = p then 1 else 0) + (if degree Q x = 2 then 1 else 0) +
      (if degree Q x = 3 then 1 else 0) + (if degree Q x = 4 then 1 else 0) := by
    have := top x
    by_cases h : x = p
    · subst x; simp [zero]
    have := low x h
    rw [ite_eq_right h]
    split_ifs <;> omega
  have count := sum_congr (s₁:=univ) rfl eq'
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,one,← card_filter,← card_filter,← card_filter] at count
  change 13 * 1 = 1 + (weak Q).card + (high Q).card + (centres Q).card at count
  obtain ⟨D,_,size⟩ := exists_subset_card_eq
    (show (weak Q).card - 2 ≤ (univ : Finset C).card by rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨D,by constructor <;> first | omega | rw [card_compl,Fintype.card_fin]; omega⟩

end Pad
end EFL13M33Three.Outside.Regular.Leaf
