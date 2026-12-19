module
public import EFL13.M33Three.LeafFiveCut
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
def centres (Q : Family) := univ.filter fun p => degree Q p = 4
def apart (Q : Family) := ∀ U ∈ tri Q, ∀ p ∈ U, degree Q p = 4 → ∀ q ∈ U, q ≠ p → degree Q q ≤ 3

theorem twoMax (sep : apart Q) (t : count Q 3 = 11) : (centres Q).card ≤ 2 := by
  have bound (T) (h : T ∈ tri Q) : (centres Q ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    have m := (mem_filter.mp c).2
    by_contra ne
    have := sep T h x b (mem_filter.mp a).2 y d (Ne.symm ne)
    omega
  have h := sum_le_sum bound
  rw [← incidence,sum_const,smul_eq_mul] at h
  have eq (x) (hx : x ∈ centres Q) : degree Q x = 4 := (mem_filter.mp hx).2
  rw [sum_congr rfl eq,sum_const,smul_eq_mul] at h
  change (tri Q).card = 11 at t
  omega

theorem mass (low : ∀ p, 2 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 4) (t : count Q 3 = 11) :
    (high Q).card + 2 * (centres Q).card = 7 := by
  have total : ∑ p : P, degree Q p = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have eq (p : P) (_ : p ∈ univ) : degree Q p =
      2 + (if degree Q p = 3 then 1 else 0) + 2 * (if degree Q p = 4 then 1 else 0) := by
    have := low p
    have := top p
    split_ifs <;> omega
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [← card_filter,← card_filter] at total
  change 13 * 2 + (high Q).card + 2 * (centres Q).card = 33 at total
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
