module
public import EFL13.M33Three.OutsideIncidence
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def away (Q : Family) (T : Line) := (tri Q).filter fun U => (T ∩ U).card = 0

theorem hits_exact {Q : Family} (lin : Linear Q) {T : Line} (ht : T ∈ tri Q) :
    (∑ p ∈ T, degree Q p) + (away Q T).card = count Q 3 + 2 := by
  rw [incidence,away,card_filter,← sum_add_distrib]
  have step (U : Line) (hu : U ∈ tri Q) :
      (T ∩ U).card + (if (T ∩ U).card = 0 then 1 else 0) = 1 + (if T = U then 2 else 0) := by
    by_cases h : T = U
    · subst U
      simp [(mem_filter.mp ht).2]
    · have b := lin T (mem_filter.mp ht).1 U (mem_filter.mp hu).1 h
      rw [ite_eq_right h]
      split <;> omega
  rw [sum_congr rfl step,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  simp only [sum_ite_eq, ite_eq_left ht]
  rfl

theorem all_scores (Q : Family) :
    (∑ T ∈ tri Q, ∑ p ∈ T, degree Q p) = ∑ p : Fin 13, degree Q p * degree Q p := by
  have one (T : Line) : (∑ p ∈ T, degree Q p) =
      ∑ p : Fin 13, if p ∈ T then degree Q p else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

def outsideLimit (t : Nat) : Nat :=
  if t = 10 then 4 else if t ≤ 12 then 5 else if t ≤ 16 then 6 else if t ≤ 19 then 7 else 8

theorem small_exterior {Q : Family} (lin : Linear Q)
    (lo : 10 ≤ count Q 3) (hi : count Q 3 ≤ 20) :
    ∃ T ∈ tri Q, (away Q T).card ≤ outsideLimit (count Q 3) := by
  let t := count Q 3
  have table : ∀ i : Fin 21, 10 ≤ i.val → ∃ k : Fin 7,
      i.val * (i.val + 1 - outsideLimit i.val) + 13 * (k.val * (k.val + 1)) <
        (2*k.val+1)*(3*i.val) := by decide +kernel
  obtain ⟨j,hj⟩ := table ⟨t,Nat.lt_succ_of_le hi⟩ lo
  let k := j.val
  change t * (t + 1 - outsideLimit t) + 13 * (k * (k + 1)) < (2*k+1)*(3*t) at hj
  have tangent : ∀ a b : Fin 7, (2*b.val+1)*a.val ≤ a.val*a.val + b.val*(b.val+1) := by decide +kernel
  have cost (p : Fin 13) (_hp : p ∈ univ) :
      (2*k+1) * degree Q p ≤ degree Q p * degree Q p + k*(k+1) :=
    tangent ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩ j
  have total : ∑ p : Fin 13, degree Q p = 3*t := by
    rw [incidence]
    simp only [univ_inter]
    have sz (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl sz,sum_const,smul_eq_mul]
    exact Nat.mul_comm _ _
  have bound := sum_le_sum cost
  rw [← mul_sum,total,sum_add_distrib,← all_scores,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at bound
  by_contra miss
  have low (T : Line) (ht : T ∈ tri Q) : (∑ p ∈ T, degree Q p) ≤ t + 1 - outsideLimit t := by
    have far : outsideLimit t < (away Q T).card := lt_of_not_ge (fun bad => miss ⟨T,ht,bad⟩)
    have eq := hits_exact lin ht
    change (∑ p ∈ T, degree Q p) + (away Q T).card = t + 2 at eq
    omega
  have upper := sum_le_sum low
  rw [sum_const,smul_eq_mul] at upper
  exact (not_le_of_gt hj) (bound.trans (Nat.add_le_add_right upper _))
end EFL13M33Three.Outside
