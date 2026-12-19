module
public import EFL13.M33Three.Tri344Third
public import EFL13.M33Three.Tri344Place
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
variable {A B C : Line} {x y z w t : Fin 13}

theorem spare3 (size : A.card = 4) (x y z : Fin 13) :
    ∃ r ∈ A, r ≠ x ∧ r ≠ y ∧ r ≠ z := by
  have le : ({x,y,z} : Line).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  obtain ⟨r,h,n⟩ := Tri345.fresh (show ({x,y,z} : Line).card < A.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at n
  exact ⟨r,h,n⟩

theorem light (sa : A.card = 4) (sb : B.card = 4) (sc : C.card = 4)
    (tb : t ∈ B) (tx : t ≠ x) (ty : t ≠ y) (tz : t ≠ z) (tw : t ≠ w)
    (xz : x ≠ z) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (xc : x ∉ C) (zc : z ∉ C) (orientation : z ∈ A ∨ x ∉ A) :
    Place A B C x y z w := by
  obtain ⟨r,ra,rx,ry,rw',rt,sel⟩ :
      ∃ r ∈ A, r ≠ x ∧ r ≠ y ∧ r ≠ w ∧ r ≠ t ∧ (r = z ∨ z ∉ A) := by
    by_cases h : z ∈ A
    · exact ⟨z,h,xz.symm,yz.symm,zw,tz.symm,Or.inl rfl⟩
    obtain ⟨r,ra,ry,rw',rt⟩ := spare3 sa y w t
    exact ⟨r,ra,fun e => orientation.resolve_left h (e ▸ ra),ry,rw',rt,Or.inr h⟩
  obtain ⟨v,vb,vz,vw,vt⟩ := spare3 sb z w t
  obtain ⟨u,ua,ur,uw,uv⟩ := spare3 sa r w v
  have uz : u ≠ z := by grind
  obtain ⟨f,g,fa,gb,fr,fu,gt,gv,sep⟩ :=
    fillTwo sa sb ra ua ur.symm tb vb vt.symm rt uv
  obtain ⟨h,hc,d,hy,hw⟩ := third sc fa.inj gb.inj yw (by rw [fr];exact rw') (by rw [gt];exact tw)
  have hx : h 0 ≠ x := fun e => xc (e ▸ hc.inside 0)
  have hz : h 1 ≠ z := fun e => zc (e ▸ hc.inside 1)
  refine ⟨_,_,_,fa,gb,hc,fun i => ⟨sep i,(d i).1.symm,(d i).2.symm⟩,?_,?_⟩
  · rw [fr,gt]
    exact ⟨rx,ry,tx,ty,hx,hy⟩
  rw [fu,gv]
  exact ⟨uz,uw,vz,vw,hz,hw⟩

theorem outsideB (sa : A.card = 4) (sb : B.card = 4) (sc : C.card = 4)
    (tb : t ∈ B) (nt : t ∉ ({x,y,z,w} : Line)) (xc : x ∉ C) (zc : z ∉ C)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    Place A B C x y z w := by
  simp only [mem_insert,mem_singleton,not_or] at nt
  obtain ⟨tx,ty,tz,tw⟩ := nt
  by_cases h : x ∈ A
  · exact flipPairs (light sa sb sc tb tz tw tx ty xz.symm xw.symm yw.symm xy zc xc (.inl h))
  exact light sa sb sc tb tx ty tz tw xz yz yw zw xc zc (.inr h)

theorem place (sa : A.card = 4) (sb : B.card = 4) (sc : C.card = 4)
    (xc : x ∉ C) (zc : z ∉ C)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    Place A B C x y z w := by
  by_cases hb : B ⊆ {x,y,z,w}
  · by_cases ha : A ⊆ {x,y,z,w}
    · exact saturated sa sb sc ha hb xc zc xy xz xw yz yw zw
    obtain ⟨i,m,n⟩ := not_subset.mp ha
    exact flipRows (outsideB sb sa sc m n xc zc xy xz xw yz yw zw)
  obtain ⟨i,m,n⟩ := not_subset.mp hb
  exact outsideB sa sb sc m n xc zc xy xz xw yz yw zw
end EFL13M33Three.Tri344
