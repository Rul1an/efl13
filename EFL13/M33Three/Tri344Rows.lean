module
public import EFL13.M33Three.Tri344Hall
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
def row4 (r s p q : Fin 13) : Paint :=
  fun i => if i = 0 then r else if i = 1 then s else if i = 2 then p else q

variable {A B C : Line} {x y z w p q r s : Fin 13}
theorem index4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem make4 (hr : r ∈ A) (hs : s ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (rs : r ≠ s) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q) (pq : p ≠ q) :
    Row A (row4 r s p q) := by
  constructor
  · intro i j
    rcases index4 i with h|h|h|h <;> rcases index4 j with k|k|k|k <;>
      rw [h,k] <;> simp [row4,rs,rp,rq,sp,sq,pq,rs.symm,rp.symm,rq.symm,sp.symm,sq.symm,pq.symm]
  intro i
  rcases index4 i with h|h|h|h <;> rw [h] <;> assumption

theorem lastTwo (size : A.card = 4) (hr : r ∈ A) (hs : s ∈ A) (rs : r ≠ s) :
    ∃ p q, Row A (row4 r s p q) := by
  have sm : s ∈ A.erase r := mem_erase.mpr ⟨rs.symm,hs⟩
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp (show ((A.erase r).erase s).card = 2 by
    rw [card_erase_of_mem sm,card_erase_of_mem hr,size])
  obtain ⟨ps,u⟩ := mem_erase.mp (show p ∈ (A.erase r).erase s by rw [eq];simp)
  obtain ⟨qs,v⟩ := mem_erase.mp (show q ∈ (A.erase r).erase s by rw [eq];simp)
  obtain ⟨pr,pa⟩ := mem_erase.mp u
  obtain ⟨qr,qa⟩ := mem_erase.mp v
  exact ⟨p,q,make4 hr hs pa qa rs pr.symm qr.symm ps.symm qs.symm pq⟩

theorem swapLast {a b : Fin 13} (h : Row A (row4 a b p q)) :
    Row A (row4 a b q p) := by
  have diff {i j : Fin 4} (ij : i ≠ j) := h.inj.ne ij
  exact make4 (h.inside 0) (h.inside 1) (h.inside 3) (h.inside 2)
    (diff (by decide : (0 : Fin 4) ≠ 1)) (diff (by decide : (0 : Fin 4) ≠ 3))
    (diff (by decide : (0 : Fin 4) ≠ 2)) (diff (by decide : (1 : Fin 4) ≠ 3))
    (diff (by decide : (1 : Fin 4) ≠ 2)) (diff (by decide : (3 : Fin 4) ≠ 2))

theorem fillTwo (sa : A.card = 4) (sb : B.card = 4)
    (xa : x ∈ A) (ya : y ∈ A) (xy : x ≠ y) (zb : z ∈ B) (wb : w ∈ B) (zw : z ≠ w)
    (xz : x ≠ z) (yw : y ≠ w) :
    ∃ f g : Paint, Row A f ∧ Row B g ∧ f 0 = x ∧ f 1 = y ∧ g 0 = z ∧ g 1 = w ∧
      ∀ i, f i ≠ g i := by
  obtain ⟨a,b,u⟩ := lastTwo sa xa ya xy
  obtain ⟨c,d,v⟩ := lastTwo sb zb wb zw
  have ab : a ≠ b := u.inj.ne (by decide : (2 : Fin 4) ≠ 3)
  have cd : c ≠ d := v.inj.ne (by decide : (2 : Fin 4) ≠ 3)
  by_cases ok : a ≠ c ∧ b ≠ d
  · refine ⟨_,_,u,v,rfl,rfl,rfl,rfl,?_⟩
    intro i
    rcases index4 i with h|h|h|h <;> rw [h]
    · exact xz
    · exact yw
    · exact ok.1
    exact ok.2
  refine ⟨_,_,u,swapLast v,rfl,rfl,rfl,rfl,?_⟩
  intro i
  rcases index4 i with h|h|h|h <;> rw [h]
  · exact xz
  · exact yw
  · change a ≠ d;grind
  change b ≠ c;grind
end EFL13M33Three.Tri344
