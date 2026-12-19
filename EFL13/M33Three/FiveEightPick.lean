module
public import EFL13.M33Three.FiveEightWeak
public import EFL13.M33Three.FiveSixPick

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {W : Line} {t s : Point → Nat}

theorem orderEight (wa : W = A ∩ B ∩ C) (na : A.card = 2)
    (eight : C.card = 8) (both : 2 ≤ (B ∩ C).card)
    (total : ∑ x ∈ C, t x ≤ 12) (pair : ∀ x y, x ≠ y → t x + t y ≤ 5)
    (few : ∀ x, t x ≤ 4) (supply : ∀ x ∈ C, 5 + mark A x + mark B x ≤ s x + t x) :
    order8 W C s := by
  have inc {w} (h : w ∈ W) : (w ∈ A ∧ w ∈ B) ∧ w ∈ C := by
    simpa only [wa,mem_inter] using h
  have bound : W.card ≤ 2 := (card_le_card (show W ⊆ A from fun _ h => (inc h).1.1)).trans_eq na
  have seven {w} (h : w ∈ W) : 7 ≤ s w + t w := by
    simpa [mark,(inc h).1.1,(inc h).1.2] using supply w (inc h).2
  have five (x) (hx : x ∈ C) : 5 ≤ s x + t x := by have := supply x hx;omega
  by_cases high : ∃ w ∈ C, 5 ≤ s w
  · obtain ⟨w,hw,sw⟩ := high
    by_cases other : ∃ y ∈ C, y ≠ w ∧ room8 W s y 3
    · obtain ⟨y,hy,yw,ry⟩ := other
      have le : ({w,y} : Line).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      obtain ⟨x,hx,no,l⟩ := sparsePick (B := C) (D := {w,y}) pair (by omega)
      simp only [mem_insert,mem_singleton,not_or] at no
      exact ⟨x,hx,y,hy,no.2,by unfold room8;have := five x hx;omega,
        ry,.inl ⟨w,hw,Ne.symm no.1,yw.symm,sw⟩⟩
    have lack (x) (hx : x ∈ C) (ne : x ≠ w) : s x + mark W x < W.card + 3 :=
      Nat.lt_of_not_ge (fun h => other ⟨x,hx,ne,h⟩)
    have full : 2 ≤ W.card := by
      by_contra! h
      have low (x) (hx : x ∈ C.erase w) : 2 ≤ t x := by
        obtain ⟨ne,hc⟩ := mem_erase.mp hx
        have := five x hc
        have := lack x hc ne
        omega
      have le := sum_le_sum low
      simp [card_erase_of_mem hw,eight] at le
      rw [← sum_erase_add _ _ hw] at total
      omega
    obtain ⟨x,hx,ne⟩ : ∃ x ∈ W, x ≠ w := by
      obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp full
      by_cases h : u = w
      · exact ⟨v,hv,h ▸ uv.symm⟩
      exact ⟨u,hu,h⟩
    have xc := (inc hx).2
    have u := lack x xc ne
    rw [show mark W x = 1 by simp [mark,hx]] at u
    have := seven hx
    have := few x
    refine ⟨x,xc,w,hw,ne,by unfold room8;omega,by unfold room8;omega,.inr ?_⟩
    intro z hz zx _
    have := pair z x zx
    have := five z hz
    omega
  have weak (w) (h : w ∈ C) : s w ≤ 4 := by
    by_contra! large
    exact high ⟨w,h,large⟩
  have one : W.card ≤ 1 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    have := seven hx
    have := seven hy
    have := weak x (inc hx).2
    have := weak y (inc hy).2
    have := pair x y ne
    omega
  exact weak8 eight one (budget8 wa eight both total supply) weak
end EFL13M33Three.TriFive
