module
public import EFL13.M33Three.ReciprocalPairBudget
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}

theorem centreCountLe (lin : Linear Q) (t : count Q 3 ≤ 19) (A B C L : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3) :
    A.card + B.card + C.card + L.card = 13 ∧ A.card ≤ 4 ∧
    3 * count Q 3 ≤ 39 + 3 * A.card + 2 * B.card + C.card ∧
    6 * A.card + 5 * B.card + 4 * C.card ≤ 3 * count Q 3 := by
  have eq : A = sixSet Q := by ext p; simp [sixSet, a p]
  have small : A.card ≤ 4 := eq ▸ sixLimit lin t
  have total : ∑ p : Fin 13, degree Q p = 3 * count Q 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three, sum_const, smul_eq_mul, Nat.mul_comm]
    rfl
  let f (S : Line) (p : Fin 13) := if p ∈ S then 1 else 0
  have mass (S : Line) : ∑ p, f S p = S.card := by
    unfold f
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have localCount (p : Fin 13) :
      f A p + f B p + f C p + f L p = 1 ∧
      degree Q p ≤ 3 + 3 * f A p + 2 * f B p + f C p ∧
      6 * f A p + 5 * f B p + 4 * f C p ≤ degree Q p := by
    have top := degree_le_six lin p
    have cases : degree Q p = 6 ∨ degree Q p = 5 ∨ degree Q p = 4 ∨ degree Q p ≤ 3 := by omega
    unfold f
    simp only [a p, b p, c p, l p]
    rcases cases with h|h|h|h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h, show degree Q p ≠ 6 by omega, show degree Q p ≠ 5 by omega,
        show degree Q p ≠ 4 by omega]
  have all := sum_congr (s₁ := univ) rfl (fun p _ => (localCount p).1)
  have lower := sum_le_sum (s := univ) (fun p _ => (localCount p).2.1)
  have upper := sum_le_sum (s := univ) (fun p _ => (localCount p).2.2)
  simp only [sum_add_distrib, ← mul_sum, mass, total, sum_const, smul_eq_mul,
    card_univ, Fintype.card_fin] at all lower upper
  exact ⟨all, small, lower, upper⟩

theorem centreCount (lin : Linear Q) (t : count Q 3 = 19) (A B C L : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3) :
    A.card + B.card + C.card + L.card = 13 ∧ A.card ≤ 4 ∧
    18 ≤ 3 * A.card + 2 * B.card + C.card ∧
    6 * A.card + 5 * B.card + 4 * C.card ≤ 57 := by
  obtain ⟨all, small, lower, upper⟩ := centreCountLe lin t.le A B C L a b c l
  exact ⟨all, small, by omega, by omega⟩

end EFL13M33Three.Outside
