module
public import EFL13.M33Three.HubTips
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h p : Fin 13}

theorem Hub.size (u : Hub Q h) (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (lo : 9 ≤ S.card) (hi : S.card ≤ 12) : (used S).card = S.card ∧ 11 ≤ S.card := by
  have cap (p) (ph : p ≠ h) := (deg_mono sub p).trans (u.rest p ph)
  have high : 4 ≤ degree S h := by
    by_contra! less
    have top (p : Fin 13) (_ : p ∈ univ) : degree S p * degree S p ≤ 3 * degree S p := by
      apply Nat.mul_le_mul_right
      by_cases ph : p = h
      · rw [ph]; omega
      exact cap p ph
    have le := sum_le_sum top
    rw [← mul_sum,volume sub] at le
    have := SixCore.strict lin sub crit lo hi
    omega
  have idn (p : Fin 13) (_ : p ∈ univ) :
      degree S p + 2*(if degree S p = 1 then 1 else 0) + (if p = h then 3 else 0) =
      3*(if 0 < degree S p then 1 else 0) + (if p = h then degree S h else 0) := by
    by_cases ph : p = h
    · subst p
      split_ifs <;> omega
    have := cap p ph
    have := u.no_two lin sub crit ph
    split_ifs <;> omega
  have eq := sum_congr rfl idn
  simp only [sum_add_distrib,← mul_sum,volume sub,sum_ite_eq',mem_univ,ite_true,← card_filter] at eq
  change 3*S.card + 2*(Regular.leaves S).card + 3 = 3*(used S).card + degree S h at eq
  obtain ⟨le,force⟩ := u.leaves lin sub crit high
  have top := (deg_mono sub h).trans u.five.le
  have five : degree S h = 5 := by
    by_cases pos : 0 < (Regular.leaves S).card
    · exact force pos
    omega
  have bound := u.tips_bound lin sub crit five hi
  have ls : Linear S := fun T ht U hu => lin T (mem_filter.mp (sub ht)).1 U (mem_filter.mp (sub hu)).1
  have inc : support S h ⊆ used S := by
    intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp ht).1,xt⟩⟩⟩
  have n := card_le_card inc
  rw [support_size ls h (by omega)] at n
  omega
end EFL13M33Three.Outside.Regular
