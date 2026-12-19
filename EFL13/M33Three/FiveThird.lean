module
public import EFL13.M33Three.FiveEightPick

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {s t : Point → Nat}

theorem third8 (eight : C.card = 8) (rem : remaining8 C s x y)
    (pair : ∀ x y, x ≠ y → t x + t y ≤ 5) (supply : ∀ x ∈ C, 5 ≤ s x + t x) :
    ∃ z ∈ C, z ≠ x ∧ z ≠ y ∧ 3 ≤ s z ∧
      ((∃ w ∈ C \ {x,y,z}, 5 ≤ s w) ∨ ∀ w ∈ C \ {x,y,z}, 4 ≤ s w) := by
  have two : ({x,y} : Line).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  rcases rem with ⟨w,hw,wx,wy,l⟩|h
  · have le := card_insert_le w ({x,y} : Line)
    obtain ⟨z,hz,no,f⟩ := sparsePick (B := C) (D := {w,x,y}) pair (by omega)
    simp only [mem_insert,mem_singleton,not_or] at no
    refine ⟨z,hz,no.2.1,no.2.2,by have := supply z hz;omega,.inl ⟨w,?_,l⟩⟩
    exact mem_sdiff.mpr ⟨hw,by simp [wx,wy,Ne.symm no.1]⟩
  obtain ⟨z,hz,no,_⟩ := sparsePick (B := C) (D := {x,y}) pair (by omega)
  simp only [mem_insert,mem_singleton,not_or] at no
  refine ⟨z,hz,no.1,no.2,by have := h z hz no.1 no.2;omega,.inr ?_⟩
  intro w hw
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hw
  exact h w hw.1 hw.2.1 hw.2.2.1
end EFL13M33Three.TriFive
