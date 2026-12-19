module
public import EFL13.M33Three.SingleClosed
public import EFL13.M33Three.HubEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {x h k : Fin 13} {T : Line}

structure Balanced (Q : Family) : Prop where
  score : energy Q = 123
  lower : ∀ p, 2 ≤ degree Q p
  upper : ∀ p, degree Q p ≤ 4
  twos : (low Q 2).card = 3
  fours : (high Q).card = 3

theorem classify (t : count Q 3 = 13) (top : ∀ p, degree Q p ≤ 4)
    (lo : 123 ≤ energy Q) (hi : energy Q ≤ 124) :
    (∃ x, degree Q x = 1 ∧ ∀ p, p ≠ x → 3 ≤ degree Q p) ∨ Balanced Q := by
  let g (p) := degree Q p * degree Q p + 12 - 7 * degree Q p
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have table : ∀ i : Fin 5, (i.val*i.val+12-7*i.val) + 7*i.val = i.val*i.val+12 ∧
      (i.val*i.val+12-7*i.val ≤ 7 → 1 ≤ i.val) ∧
      (i.val*i.val+12-7*i.val ≤ 1 → 3 ≤ i.val) ∧
      (2 ≤ i.val → (i.val*i.val+12-7*i.val) = 2*(if i.val = 2 then 1 else 0)) := by decide +kernel
  have eq (p : Fin 13) := table ⟨degree Q p,Nat.lt_succ_of_le (top p)⟩
  have eg : ∑ p, (g p + 7 * degree Q p) = ∑ p, (degree Q p * degree Q p + 12) :=
    sum_congr rfl (fun p _ => (eq p).1)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eg
  unfold energy at lo hi
  by_cases one : ∃ x, degree Q x = 1
  · obtain ⟨z,dz⟩ := one
    left
    refine ⟨z,dz,fun p pz => ?_⟩
    rw [← add_sum_erase _ _ (mem_univ z)] at eg
    have gz : g z = 6 := by simp [g,dz]
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨pz,mem_univ p⟩)
    exact (eq p).2.2.1 (show g p ≤ 1 by omega)
  right
  have lower (p) : 2 ≤ degree Q p := by
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have pos : 1 ≤ degree Q p := (eq p).2.1 (show g p ≤ 7 by omega)
    have no : degree Q p ≠ 1 := fun e => one ⟨p,e⟩
    omega
  have l : ∑ p, g p = 2 * (low Q 2).card := by
    rw [low,card_filter,mul_sum]
    exact sum_congr rfl fun p _ => (eq p).2.2.2 (lower p)
  have point (p : Fin 13) (_ : p ∈ univ) :
      degree Q p + (if degree Q p = 2 then 1 else 0) = 3 + (if 4 ≤ degree Q p then 1 else 0) := by
    have := lower p
    have := top p
    split_ifs <;> omega
  have relation := sum_congr rfl point
  rw [sum_add_distrib,sum_add_distrib,total,← card_filter,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at relation
  change 39 + (low Q 2).card = 13*3 + (high Q).card at relation
  exact ⟨by unfold energy; omega,lower,top,by omega,by omega⟩

theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ Balanced Q) → Colorable Q) : Colorable Q := by
  apply reduce_hub lin sz cov cap t
  intro lo piv upper
  by_cases hi : energy Q ≤ 124
  · rcases classify t (upper hi) lo hi with ⟨p,dp,rest⟩|balanced
    · exact colour lin sz cov cap t dp rest (upper hi)
    exact solve piv (.inr balanced)
  exact solve piv (.inl (by omega))
end EFL13M33Three.Outside.Regular.Single
