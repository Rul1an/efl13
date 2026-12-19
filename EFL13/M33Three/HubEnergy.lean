module
public import EFL13.M33Three.HubClosed
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h p : Fin 13}

theorem hub_of_high (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 124)
    (high : 5 ≤ degree Q h) : Hub Q h := by
  let f (p) := degree Q p * degree Q p + 6 - 5 * degree Q p
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have table : ∀ i : Fin 7, (i.val*i.val+6-5*i.val) + 5*i.val = i.val*i.val+6 ∧
      (5 ≤ i.val → 6 ≤ i.val*i.val+6-5*i.val ∧ (i.val*i.val+6-5*i.val ≤ 7 → i.val = 5)) ∧
      (i.val*i.val+6-5*i.val ≤ 1 → 2 ≤ i.val ∧ i.val ≤ 3) := by decide +kernel
  have eq (p : Fin 13) := table ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩
  have ef : ∑ p, (f p + 5 * degree Q p) = ∑ p, (degree Q p * degree Q p + 6) :=
    sum_congr rfl (fun p _ => (eq p).1)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ef
  unfold energy at hi
  rw [← add_sum_erase _ _ (mem_univ h)] at ef
  have six : 6 ≤ f h := ((eq h).2.1 high).1
  have five := ((eq h).2.1 high).2 (show f h ≤ 7 by omega)
  have rest (p) (ph : p ≠ h) : 2 ≤ degree Q p ∧ degree Q p ≤ 3 := by
    have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ph,mem_univ p⟩)
    exact (eq p).2.2 (show f p ≤ 1 by omega)
  refine ⟨five,fun p ph => (rest p ph).2,fun p => ?_⟩
  by_cases ph : p = h
  · subst p; exact le_trans (by decide : 2 ≤ 5) five.ge
  exact (rest p ph).1

theorem colour_high124 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (hi : energy Q ≤ 124) (high : 5 ≤ degree Q h) : Colorable Q :=
  (hub_of_high lin t hi high).colour lin sz cov cap t

theorem reduce_hub (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : 123 ≤ energy Q → Pivot Q → (energy Q ≤ 124 → ∀ p, degree Q p ≤ 4) →
      Colorable Q) : Colorable Q := by
  apply reduce123 lin sz cov cap t
  intro lo pivot
  by_cases col : Colorable Q
  · exact col
  apply solve lo pivot
  intro hi p
  by_contra! high
  exact col (colour_high124 lin sz cov cap t hi high)
end EFL13M33Three.Outside.Regular
