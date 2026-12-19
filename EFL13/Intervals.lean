module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFLIntervals
open Finset
variable {n : ℕ}

private noncomputable def idx (s : Finset (Fin n)) (x : s) : Fin s.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe s) x

private theorem idx_inj (s : Finset (Fin n)) : Function.Injective (idx s) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).injective

/-- Label the four regions A-only, intersection, B-only and exterior consecutively. -/
theorem labelled (A B : Finset (Fin n)) :
    ∃ (e : Fin n ≃ Fin n) (u v w : ℕ), u+v+w ≤ n ∧
      u = (A \ B).card ∧ v = (A ∩ B).card ∧ w = (B \ A).card ∧
      (∀ x, x ∈ A ↔ (e x).val < u+v) ∧
      (∀ x, x ∈ B ↔ u ≤ (e x).val ∧ (e x).val < u+v+w) := by
  classical
  let X := A \ B
  let I := A ∩ B
  let Y := B \ A
  let Z := (A ∪ B)ᶜ
  have ha : X.card + I.card = A.card := card_sdiff_add_card_inter A B
  have hb : Y.card + I.card = B.card := by
    simpa [Y,I,inter_comm] using card_sdiff_add_card_inter B A
  have hu := card_union_add_card_inter A B
  have hz : Z.card + (A ∪ B).card = n := by simpa only [Z,Fintype.card_fin] using card_compl_add_card (A ∪ B)
  have total : X.card+I.card+Y.card+Z.card = n := by dsimp [I] at *; omega
  let f (x : Fin n) : Fin n :=
    if hX : x ∈ X then ⟨(idx X ⟨x,hX⟩).val, by have := (idx X ⟨x,hX⟩).isLt; omega⟩
    else if hI : x ∈ I then ⟨X.card+(idx I ⟨x,hI⟩).val, by have := (idx I ⟨x,hI⟩).isLt; omega⟩
    else if hY : x ∈ Y then ⟨X.card+I.card+(idx Y ⟨x,hY⟩).val, by have := (idx Y ⟨x,hY⟩).isLt; omega⟩
    else
      have hZ : x ∈ Z := by
        simp_all only [X,I,Y,Z,mem_sdiff,mem_inter,mem_compl,mem_union]; tauto
      ⟨X.card+I.card+Y.card+(idx Z ⟨x,hZ⟩).val, by have := (idx Z ⟨x,hZ⟩).isLt; omega⟩

  have pieces (x : Fin n) :
      (∃ h : x ∈ X, (f x).val = (idx X ⟨x,h⟩).val) ∨
      (∃ h : x ∈ I, (f x).val = X.card + (idx I ⟨x,h⟩).val) ∨
      (∃ h : x ∈ Y, (f x).val = X.card + I.card + (idx Y ⟨x,h⟩).val) ∨
      (∃ h : x ∈ Z, (f x).val = X.card + I.card + Y.card + (idx Z ⟨x,h⟩).val) := by
    by_cases h : x ∈ X
    · exact Or.inl ⟨h,by simp [f,h]⟩
    by_cases i : x ∈ I
    · exact Or.inr (Or.inl ⟨i,by simp [f,h,i]⟩)
    by_cases y : x ∈ Y
    · exact Or.inr (Or.inr (Or.inl ⟨y,by simp [f,h,i,y]⟩))
    have z : x ∈ Z := by simp_all only [X,I,Y,Z,mem_sdiff,mem_inter,mem_compl,mem_union]; tauto
    exact Or.inr (Or.inr (Or.inr ⟨z,by simp [f,h,i,y]⟩))
  have inj : Function.Injective f := by
    intro x y he
    have eq := congrArg Fin.val he
    rcases pieces x with ⟨hx,ex⟩ | ⟨hx,ex⟩ | ⟨hx,ex⟩ | ⟨hx,ex⟩ <;>
      rcases pieces y with ⟨hy,ey⟩ | ⟨hy,ey⟩ | ⟨hy,ey⟩ | ⟨hy,ey⟩
    all_goals
      have xbound := (idx _ ⟨x,hx⟩).isLt
      have ybound := (idx _ ⟨y,hy⟩).isLt
      first
      | exact congrArg Subtype.val
          (idx_inj _ (show idx _ ⟨x,hx⟩ = idx _ ⟨y,hy⟩ from Fin.ext (by omega)))
      | omega
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨e,X.card,I.card,Y.card,by omega,rfl,rfl,rfl,?_,?_⟩
  · intro x
    change x ∈ A ↔ (f x).val < X.card+I.card
    rcases pieces x with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
    · have hx : x ∈ A := (mem_sdiff.mp h).1
      have := (idx X ⟨x,h⟩).isLt
      simp only [hx,true_iff]; omega
    · have hx : x ∈ A := (mem_inter.mp h).1
      have := (idx I ⟨x,h⟩).isLt
      simp only [hx,true_iff]; omega
    · have hx : x ∉ A := (mem_sdiff.mp h).2
      have := (idx Y ⟨x,h⟩).isLt
      simp only [hx,false_iff]; omega
    · have hx : x ∉ A := fun ha => (mem_compl.mp h) (mem_union_left _ ha)
      have := (idx Z ⟨x,h⟩).isLt
      simp only [hx,false_iff]; omega
  · intro x
    change x ∈ B ↔ X.card ≤ (f x).val ∧ (f x).val < X.card+I.card+Y.card
    rcases pieces x with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
    · have hx : x ∉ B := (mem_sdiff.mp h).2
      have := (idx X ⟨x,h⟩).isLt
      simp only [hx,false_iff]; omega
    · have hx : x ∈ B := (mem_inter.mp h).2
      have := (idx I ⟨x,h⟩).isLt
      simp only [hx,true_iff]; omega
    · have hx : x ∈ B := (mem_sdiff.mp h).1
      have := (idx Y ⟨x,h⟩).isLt
      simp only [hx,true_iff]; omega
    · have hx : x ∉ B := fun hb => (mem_compl.mp h) (mem_union_right _ hb)
      have := (idx Z ⟨x,h⟩).isLt
      simp only [hx,false_iff]; omega
end EFLIntervals
