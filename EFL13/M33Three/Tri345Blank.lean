module
public import EFL13.M33Three.Tri345Deck
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
theorem blank {a b c x y : Nat} (p : Accept a b c) (q : Accept x y y) :
    ∃ k : Fin 13, 4 ≤ k.val ∧ k.val < 9 ∧
      k.val ≠ a ∧ k.val ≠ b ∧ k.val ≠ c ∧ k.val ≠ x ∧ k.val ≠ y := by
  let S : Finset Nat := {4,5,6,7,8}
  let D : Finset Nat := {a,b,c,x,y}
  have miss : ¬ S ⊆ D := by
    intro inc
    have le : D.card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
    have eq : S = D := eq_of_subset_of_card_le inc (by rw [show S.card = 5 by decide];exact le)
    have hi (v) (h : v ∈ D) : 4 ≤ v := by
      rw [← eq] at h
      simp only [S,mem_insert,mem_singleton] at h
      omega
    have ha := hi a (by simp [D])
    have hb := hi b (by simp [D])
    have hc := hi c (by simp [D])
    have hx := hi x (by simp [D])
    have hy := hi y (by simp [D])
    have h : 8 ∈ D := inc (by simp [S])
    simp only [D,mem_insert,mem_singleton] at h
    unfold Accept at p q
    omega
  obtain ⟨k,hk,out⟩ := not_subset.mp miss
  simp only [S,mem_insert,mem_singleton] at hk
  simp only [D,mem_insert,mem_singleton] at out
  exact ⟨⟨k,by omega⟩,by simp only; omega⟩
end EFL13M33Three.Tri345
