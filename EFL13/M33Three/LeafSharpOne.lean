module
public import EFL13.M33Three.LeafSharpPlane
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem mass8 (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) (top : ∀ p, degree Q p ≤ 4) (t : count Q 3 = 11) :
    (high Q).card + 2 * (centres Q).card = 8 := by
  have total : ∑ p : P, degree Q p = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have eq (x : P) (_ : x ∈ univ) : degree Q x + (if x = p then 1 else 0) =
      2 + (if degree Q x = 3 then 1 else 0) + 2 * (if degree Q x = 4 then 1 else 0) := by
    have := top x
    by_cases h : x = p
    · subst x; simp [one]
    have := low x h
    rw [ite_eq_right h]
    split_ifs <;> omega
  have extra : ∑ x : P, (if x = p then 1 else 0 : ℕ) = 1 := by simp
  have more := sum_congr (s₁:=univ) rfl eq
  rw [sum_add_distrib,total,extra,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at more
  rw [← card_filter,← card_filter] at more
  change 33 + 1 = 13 * 2 + (high Q).card + 2 * (centres Q).card at more
  omega

theorem oneLeaf (lin : Linear Q) (t : count Q 3 = 11)
    (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (pos : 0 < (centres Q).card)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) :
    Six (tri Q) ∨ (centres Q).card = 1 ∧ Plane Q (high Q ∪ centres Q) :=
  planeOrSix lin top sep (mass8 one low top t).le pos
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
