module
public import EFL13.M33Three.ReciprocalCentreCount
public import EFL13.M33Three.ReciprocalCentreMass
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

theorem lowMass17 {Q : Family} (lin : Linear Q) (t : count Q 3 = 17)
    (A B C L R : Line) (a : ∀ p, p ∈ A ↔ degree Q p = 6)
    (b : ∀ p, p ∈ B ↔ degree Q p = 5) (c : ∀ p, p ∈ C ↔ degree Q p = 4)
    (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3) (r : ∀ p, p ∈ R ↔ degree Q p ≤ 2) :
    (6*A.card + 5*B.card + 4*C.card + (∑ T ∈ tri Q, (T ∩ L).card) = 51) ∧
    (2*(∑ T ∈ tri Q, (T ∩ L).card) + (∑ T ∈ tri Q, (T ∩ R).card) ≤ 6*L.card) := by
  let f (S : Line) (p : Fin 13) := if p ∈ S then degree Q p else 0
  have mass (S : Line) : (∑ p, f S p) = ∑ T ∈ tri Q, (T ∩ S).card := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,incidence]
    exact sum_congr rfl fun T _ => congrArg card (inter_comm S T)
  have total : (∑ p : Fin 13, degree Q p) = 51 := by
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 17 at t
    rw [incidence]
    simp only [univ_inter]
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have splitMass (p : Fin 13) :
      f A p + f B p + f C p + f L p = degree Q p := by
    have top := degree_le_six lin p
    unfold f
    simp only [a p,b p,c p,l p]
    split_ifs <;> omega
  have budget (p : Fin 13) :
      2 * f L p + f R p ≤ 6 * (if p ∈ L then 1 else 0) := by
    unfold f
    simp only [l p,r p]
    split_ifs <;> omega
  have eq := sum_congr (s₁ := univ) rfl (fun p _ => splitMass p)
  have le := sum_le_sum (s := univ) (fun p _ => budget p)
  simp only [sum_add_distrib,← mul_sum,mass,total] at eq le
  rw [centreUniform A 6 (fun p m => (a p).mp m),
    centreUniform B 5 (fun p m => (b p).mp m),
    centreUniform C 4 (fun p m => (c p).mp m)] at eq
  rw [← card_filter,filter_mem_eq_inter,univ_inter] at le
  exact ⟨eq,le⟩

end EFL13M33Three.Outside
