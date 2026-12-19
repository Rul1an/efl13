module
public import EFL13.M33Three.ReciprocalCentreMass
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

theorem sixTwice {Q : Family} (lin : Linear Q) (A : Line)
    (a : ∀ p ∈ A, degree Q p = 6) :
    (∑ T ∈ tri Q, (T ∩ A).card * ((T ∩ A).card - 1)) = A.card * (A.card - 1) := by
  have cross := centreCross lin A Aᶜ disjoint_compl_right a
  have row (T) (t : T ∈ tri Q) :
      (T ∩ A).card * ((T ∩ A).card - 1) + (T ∩ A).card * (T ∩ Aᶜ).card =
      (T ∩ A).card * 2 := by
    have parts : (T ∩ A).card + (T ∩ Aᶜ).card = 3 := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_compl_right : Disjoint A Aᶜ)), ← inter_union_distrib_left,
        show A ∪ Aᶜ = univ by ext x; simp, inter_univ]
      exact (mem_filter.mp t).2
    rw [← Nat.mul_add]
    by_cases zero : (T ∩ A).card = 0
    · simp [zero]
    exact congrArg ((T ∩ A).card * ·) (by omega)
  apply Nat.add_right_cancel (m := A.card * Aᶜ.card)
  conv_lhs => rhs; rw [← cross]
  rw [← sum_add_distrib, sum_congr rfl row, ← sum_mul, centreUniform A 6 a, ← Nat.mul_add]
  by_cases zero : A.card = 0
  · simp [zero]
  have parts : A.card + Aᶜ.card = 13 := by
    rw [card_add_card_compl,Fintype.card_fin]
  rw [show A.card - 1 + Aᶜ.card = 12 by omega]
  omega

end EFL13M33Three.Outside
