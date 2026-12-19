module
public import EFL13.M33Three.Tri344Rows
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
def Place (A B C : Line) (x y z w : Fin 13) :=
  ∃ f g h : Paint, Row A f ∧ Row B g ∧ Row C h ∧
    (∀ i, f i ≠ g i ∧ f i ≠ h i ∧ g i ≠ h i) ∧
    (f 0 ≠ x ∧ f 0 ≠ y ∧ g 0 ≠ x ∧ g 0 ≠ y ∧ h 0 ≠ x ∧ h 0 ≠ y) ∧
    (f 1 ≠ z ∧ f 1 ≠ w ∧ g 1 ≠ z ∧ g 1 ≠ w ∧ h 1 ≠ z ∧ h 1 ≠ w)

variable {A B C : Line} {x y z w : Fin 13}

theorem flipRows (p : Place A B C x y z w) : Place B A C x y z w := by
  obtain ⟨f,g,h,fa,gb,hc,sep,zr,one⟩ := p
  exact ⟨g,f,h,gb,fa,hc,fun i => ⟨(sep i).1.symm,(sep i).2.2,(sep i).2.1⟩,by tauto,by tauto⟩

theorem flipPairs (p : Place A B C x y z w) : Place A B C z w x y := by
  let e := Equiv.swap (0 : Fin 4) 1
  obtain ⟨f,g,h,fa,gb,hc,sep,zr,one⟩ := p
  have move {R : Line} {k : Paint} (r : Row R k) : Row R (k ∘ e) :=
    ⟨r.inj.comp e.injective,fun i => r.inside (e i)⟩
  refine ⟨_,_,_,move fa,move gb,move hc,fun i => sep (e i),?_,?_⟩
  · simpa only [Function.comp_apply,e,Equiv.swap_apply_left] using one
  simpa only [Function.comp_apply,e,Equiv.swap_apply_right] using zr

theorem saturated (sa : A.card = 4) (sb : B.card = 4) (sc : C.card = 4)
    (ua : A ⊆ {x,y,z,w}) (ub : B ⊆ {x,y,z,w}) (xc : x ∉ C) (zc : z ∉ C)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    Place A B C x y z w := by
  have ea := eq_of_subset_of_card_le ua (by simp [sa,xy,xz,xw,yz,yw,zw])
  have eb := eq_of_subset_of_card_le ub (by simp [sb,xy,xz,xw,yz,yw,zw])
  have fa : Row A (row4 z x y w) :=
    make4 (by simp [ea]) (by simp [ea]) (by simp [ea]) (by simp [ea])
      xz.symm yz.symm zw xy xw yw
  have gb : Row B (row4 w y x z) :=
    make4 (by simp [eb]) (by simp [eb]) (by simp [eb]) (by simp [eb])
      yw.symm xw.symm zw.symm xy.symm yz xz
  have le : C.card ≤ (C \ {y,w}).card + ({y,w} : Line).card := card_le_card_sdiff_add_card
  rw [card_pair yw] at le
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (C \ {y,w}).card by omega)
  obtain ⟨ic,iy⟩ := mem_sdiff.mp hi
  obtain ⟨jc,jy⟩ := mem_sdiff.mp hj
  simp only [mem_insert,mem_singleton,not_or] at iy jy
  obtain ⟨u,v,rc⟩ := lastTwo sc ic jc ij
  have uv : u ≠ v := rc.inj.ne (by decide : (2 : Fin 4) ≠ 3)
  obtain ⟨p,q,hc,yp,wq⟩ : ∃ p q, Row C (row4 i j p q) ∧ y ≠ p ∧ w ≠ q := by
    by_cases h : y ≠ u ∧ w ≠ v
    · exact ⟨u,v,rc,h⟩
    exact ⟨v,u,swapLast rc,by grind,by grind⟩
  have nx (t) (ht : t ∈ C) : x ≠ t := fun e => xc (e.symm ▸ ht)
  have nz (t) (ht : t ∈ C) : z ≠ t := fun e => zc (e.symm ▸ ht)
  refine ⟨_,_,_,fa,gb,hc,?_,⟨xz.symm,yz.symm,xw.symm,yw.symm,(nx _ ic).symm,iy.1⟩,
    ⟨xz,xw,yz,yw,(nz _ jc).symm,jy.2⟩⟩
  intro t
  rcases index4 t with ht|ht|ht|ht <;> rw [ht]
  · exact ⟨zw,nz _ ic,Ne.symm iy.2⟩
  · exact ⟨xy,nx _ jc,Ne.symm jy.1⟩
  · exact ⟨xy.symm,yp,nx _ (hc.inside 2)⟩
  exact ⟨zw.symm,wq,nz _ (hc.inside 3)⟩
end EFL13M33Three.Tri344
