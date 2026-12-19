module
public import EFL13.M33Three.FivePalette
public import EFL13.M33Three.FiveSelect

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {i j l : Point}

theorem close8 (pg : Proper (core Q T) g)
    {P : Line} (seven : P.card = 7) (sub : ∀ w, avail Q T c g k w ⊆ P)
    (eight : C.card = 8) (ij : i ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (hi : i ∈ avail Q T c g k x) (hj : j ∈ avail Q T c g k y) (hl : l ∈ avail Q T c g k z)
    (s : (∃ w ∈ C \ {x,y,z}, 5 ≤ (avail Q T c g k w).card) ∨
       ∀ w ∈ C \ {x,y,z}, 4 ≤ (avail Q T c g k w).card) :
    ∃ w ∈ C, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ ∃ q ∈ avail Q T c g k w,
      q ≠ i ∧ q ≠ j ∧ q ≠ l ∧ diffMate (partner Q T g) ⟨c,z,l⟩ ⟨c,w,q⟩ := by
  let U := C \ {x,y,z}
  let D : Line := {i,j,l}
  let p := partner Q T g z l
  have size : D.card = 3 := by simp [D,ij,li.symm,lj.symm]
  have dp : D ⊆ P := insert_subset (sub _ hi) (insert_subset (sub _ hj) (singleton_subset_iff.mpr (sub _ hl)))
  have left : (P \ D).card ≤ 4 := by rw [card_sdiff_of_subset dp,seven,size]
  have find : ∃ w ∈ U, ∃ q ∈ avail Q T c g k w, q ∉ D ∧
      (partner Q T g w q = w ∨ partner Q T g w q ≠ p) := by
    rcases s with ⟨w,hw,high⟩|all
    · obtain ⟨q,hq,n,e⟩ := avoidFew Q T g w (avail Q T c g k w) D {p}
        (by rw [card_singleton];omega)
      rw [mem_singleton] at e
      exact ⟨w,hw,q,hq,n,e⟩
    have le : ({x,y,z} : Line).card ≤ 3 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    have room : 5 ≤ U.card := by
      have h : C.card ≤ U.card + ({x,y,z} : Line).card := card_le_card_sdiff_add_card
      omega
    exact lastFive pg U P D room left size.le (fun x _ => sub x) all p
  obtain ⟨w,hw,q,hq,n,e⟩ := find
  simp only [U,D,mem_sdiff,mem_insert,mem_singleton,not_or] at hw n
  exact ⟨w,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,q,hq,n.1,n.2.1,n.2.2,.inr e⟩
end EFL13M33Three.TriFive
