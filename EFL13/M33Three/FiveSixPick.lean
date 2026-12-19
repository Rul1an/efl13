module
public import EFL13.M33Three.FiveOutside
public import EFL13.M33Three.FiveLoad

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {t : Point → Nat} {W : Line}

theorem sparsePick {D : Line} (pair : ∀ x y, x ≠ y → t x + t y ≤ 5)
    (room : D.card + 2 ≤ B.card) : ∃ x ∈ B, x ∉ D ∧ t x ≤ 2 := by
  have b : B.card ≤ (B \ D).card + D.card := card_le_card_sdiff_add_card
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (B \ D).card by omega)
  obtain ⟨h,n⟩ := mem_sdiff.mp hx
  obtain ⟨h',n'⟩ := mem_sdiff.mp hy
  by_cases le : t x ≤ 2
  · exact ⟨x,h,n,le⟩
  exact ⟨y,h',n',by have := pair x y ne;omega⟩

def firstRoom (A B W : Line) (t : Point → Nat) (x : Point) (j : Nat) :=
  t x + W.card + j ≤ 4 + mark A x + mark B x + mark W x

theorem sixPick (wa : W = A ∩ B ∩ C) (na : A.card = 2) (nb : B.card = 6)
    (nc : C.card = 6) (both : 2 ≤ (B ∩ C).card)
    (pair : ∀ x y, x ≠ y → t x + t y ≤ 5) (few : ∀ x, t x ≤ 4)
    (total : ∑ x ∈ C, t x ≤ 12) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ firstRoom A C W t x 1 ∧ firstRoom A C W t y 3 ∧
    ∃ v ∈ C, t v ≤ 1 ∨ (t v ≤ 2 ∧ (v ∈ A ∨ v ∈ B ∧ v ≠ x ∧ v ≠ y)) := by
  have inc {w} (h : w ∈ W) : (w ∈ A ∧ w ∈ B) ∧ w ∈ C := by
    simpa only [wa,mem_inter] using h
  have wlim : W.card ≤ 2 := (card_le_card (show W ⊆ A from fun _ h => (inc h).1.1)).trans_eq na
  have reserve (x y : Point) (p : ∃ z ∈ C, z ∈ A ∨ z ∈ B ∧ z ≠ x ∧ z ≠ y) :
      ∃ v ∈ C, t v ≤ 1 ∨ (t v ≤ 2 ∧ (v ∈ A ∨ v ∈ B ∧ v ≠ x ∧ v ≠ y)) := by
    by_cases h : ∃ v ∈ C, t v ≤ 1
    · obtain ⟨v,hv,l⟩ := h
      exact ⟨v,hv,.inl l⟩
    push Not at h
    obtain ⟨z,hz,a⟩ := p
    exact ⟨z,hz,.inr ⟨sixFlat nc total h z hz,a⟩⟩
  have room {x} (h : x ∈ W) (j : Nat) (bd : t x + W.card + j ≤ 7) :
      firstRoom A C W t x j := by
    simpa [firstRoom,mark,(inc h).1.1,(inc h).2,h] using bd
  by_cases full : W.card = 2
  · obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < W.card by omega)
    have small : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ t y ≤ 2 := by
      by_cases h : t v ≤ 2
      · exact ⟨u,hu,v,hv,uv,h⟩
      exact ⟨v,hv,u,hu,uv.symm,by have := pair u v uv;omega⟩
    obtain ⟨x,hx,y,hy,ne,le⟩ := small
    exact ⟨x,(inc hx).1.2,y,(inc hy).1.2,ne,room hx _ (by have := few x;omega),
      room hy _ (by omega),reserve x y ⟨x,(inc hx).2,.inl (inc hx).1.1⟩⟩
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp both
  have chooseY : ∃ y ∈ B, firstRoom A C W t y 3 ∧ ∃ z ∈ C, z ∈ A ∨ z ∈ B ∧ z ≠ y := by
    by_cases pos : W.Nonempty
    · obtain ⟨w,hw⟩ := pos
      by_cases small : t w ≤ 3
      · exact ⟨w,(inc hw).1.2,room hw _ (by omega),w,(inc hw).2,.inl (inc hw).1.1⟩
      obtain ⟨y,h,ne⟩ : ∃ y ∈ B ∩ C, y ≠ w := by
        by_cases f : u = w
        · exact ⟨v,hv,f ▸ uv.symm⟩
        exact ⟨u,hu,f⟩
      refine ⟨y,(mem_inter.mp h).1,?_,w,(inc hw).2,.inl (inc hw).1.1⟩
      have := pair y w ne
      unfold firstRoom
      rw [show mark C y = 1 by simp [mark,(mem_inter.mp h).2]]
      omega
    have zero := not_nonempty_iff_eq_empty.mp pos
    have ygood {y} (h : y ∈ B ∩ C) (l : t y ≤ 2) : firstRoom A C W t y 3 := by
      unfold firstRoom
      rw [show mark C y = 1 by simp [mark,(mem_inter.mp h).2],zero,card_empty]
      omega
    by_cases h : t u ≤ 2
    · exact ⟨u,(mem_inter.mp hu).1,ygood hu h,v,(mem_inter.mp hv).2,.inr ⟨(mem_inter.mp hv).1,uv.symm⟩⟩
    exact ⟨v,(mem_inter.mp hv).1,ygood hv (by have := pair u v uv;omega),
      u,(mem_inter.mp hu).2,.inr ⟨(mem_inter.mp hu).1,uv⟩⟩
  obtain ⟨y,hy,ey,z,hz,p⟩ := chooseY
  have le : ({y,z} : Line).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨x,hx,no,l⟩ := sparsePick (B := B) (D := {y,z}) pair (by omega)
  simp only [mem_insert,mem_singleton,not_or] at no
  refine ⟨x,hx,y,hy,no.1,by unfold firstRoom;omega,ey,reserve x y ⟨z,hz,?_⟩⟩
  exact p.imp_right (fun h => ⟨h.1,Ne.symm no.2,h.2⟩)
end EFL13M33Three.TriFive
