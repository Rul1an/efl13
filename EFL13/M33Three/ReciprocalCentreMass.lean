module
public import EFL13.M33Three.ReciprocalPairBudget
public import EFL13.M33Three.ReciprocalSixPoint
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}

theorem centreCross (lin : Linear Q) (P R : Line) (dis : Disjoint P R)
    (six : ∀ p ∈ P, degree Q p = 6) :
    (∑ T ∈ tri Q, (T ∩ P).card * (T ∩ R).card) = P.card * R.card := by
  have point (p) (hp : p ∈ P) :
      (∑ T ∈ (tri Q).filter (p ∈ ·), (T ∩ R).card) = R.card := by
    have out : p ∉ R := disjoint_left.mp dis hp
    have eq (T : Line) : (T.erase p) ∩ R = T ∩ R := by
      ext q
      simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => out (e ▸ h.2),h.1⟩,h.2⟩⟩
    have total := sixSum lin (six p hp) (fun q => if q ∈ R then 1 else 0)
    simp only [← card_filter, filter_mem_eq_inter, eq, univ_inter, ite_eq_right out, add_zero] at total
    exact total
  have row (T : Line) :
      (T ∩ P).card * (T ∩ R).card =
      ∑ p ∈ P, if p ∈ T then (T ∩ R).card else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, inter_comm P T]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [← sum_filter]
  rw [sum_congr rfl point, sum_const, smul_eq_mul]

theorem centrePairs (lin : Linear Q) (P : Line) :
    (∑ T ∈ tri Q, (T ∩ P).card * ((T ∩ P).card - 1)) ≤ P.card * (P.card - 1) := by
  have twice (n : ℕ) : n * (n - 1) = n.choose 2 * 2 := by
    simpa using (Nat.choose_succ_right_eq n 1).symm
  have row (T : Line) : (T ∩ P).card * ((T ∩ P).card - 1) = (P ∩ T).card.choose 2 * 2 := by
    rw [twice, inter_comm T P]
  simp_rw [row]
  rw [← sum_mul, twice]
  exact Nat.mul_le_mul_right _ (pairBudget lin P)

theorem centreUniform (P : Line) (d : ℕ) (uniform : ∀ p ∈ P, degree Q p = d) :
    (∑ T ∈ tri Q, (T ∩ P).card) = d * P.card := by
  have row (T : Line) : (T ∩ P).card = (P ∩ T).card := by rw [inter_comm]
  simp_rw [row]
  rw [← incidence, sum_congr rfl uniform, sum_const, smul_eq_mul, Nat.mul_comm]

end EFL13M33Three.Outside
