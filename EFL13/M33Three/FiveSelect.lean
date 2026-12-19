module
public import EFL13.M33Three.FiveDebt

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {W : Line} {i j u v : Point}

theorem avoidFew (Q : Family) (T : Line) (g : Line → Point) (x : Point)
    (S D W : Line) (room : W.card + D.card + 1 ≤ S.card + mark W x) :
    ∃ i ∈ S, i ∉ D ∧ (partner Q T g x i = x ∨ partner Q T g x i ∉ W) := by
  let banned := (W.erase x).image (fun y => g {x,y}) ∪ D
  have sm : (W.erase x).card + mark W x = W.card := by
    by_cases h : x ∈ W
    · have := card_pos.mpr ⟨x,h⟩
      rw [card_erase_of_mem h,mark,ite_eq_left h]
      omega
    simp [mark,h]
  have le : banned.card ≤ (W.erase x).card + D.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  obtain ⟨i,hi,no⟩ := fresh (A := S) (D := banned) (by omega)
  refine ⟨i,hi,fun p => no (mem_union_right _ p),?_⟩
  by_cases e : partner Q T g x i = x
  · exact .inl e
  exact .inr (fun p => no (mem_union_left _
    (mem_image.mpr ⟨_,mem_erase.mpr ⟨e,p⟩,partner_spec Q T g x i e⟩)))

theorem firstPair (S : Point → Line) (r : Point) (g : Line → Point) (Q : Family) (T : Line)
    (one : W.card + 1 ≤ (S x).card + mark W x)
    (three : W.card + 3 ≤ (S y).card + mark W y) :
    ∃ i ∈ S x, ∃ j ∈ S y, i ≠ j ∧
      safeMate (partner Q T g) W ⟨r,x,i⟩ ∧ safeMate (partner Q T g) W ⟨r,y,j⟩ ∧
      diffMate (partner Q T g) ⟨r,x,i⟩ ⟨r,y,j⟩ := by
  obtain ⟨i,hi,_,a⟩ := avoidFew Q T g x (S x) ∅ W (by simpa using one)
  let p := partner Q T g x i
  have le := card_insert_le i ({g {y,p}} : Line)
  rw [card_singleton] at le
  obtain ⟨j,hj,no,b⟩ := avoidFew Q T g y (S y) {i,g {y,p}} W (by omega)
  refine ⟨i,hi,j,hj,fun e => no (mem_insert.mpr (.inl e.symm)),a,b,?_⟩
  by_cases e : partner Q T g y j = y
  · exact .inr (.inl e)
  refine .inr (.inr ?_)
  intro h
  have q : partner Q T g y j = p := h
  have f := partner_spec Q T g y j e
  rw [q] at f
  exact no (mem_insert_of_mem (mem_singleton.mpr f.symm))

theorem finalPair (S : Point → Line) (r : Point) (g : Line → Point) (Q : Family) (T : Line)
    (one : 1 ≤ (S x).card) (three : 3 ≤ (S y).card) :
    ∃ i ∈ S x, ∃ j ∈ S y, i ≠ j ∧ diffMate (partner Q T g) ⟨r,x,i⟩ ⟨r,y,j⟩ := by
  obtain ⟨i,h,j,l,n,_,_,d⟩ := firstPair (W := ∅) (x := x) (y := y) S r g Q T
    (by simpa [mark] using one) (by simpa [mark] using three)
  exact ⟨i,h,j,l,n,d⟩
end EFL13M33Three.TriFive
