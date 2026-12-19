module
public import EFL13.M33Three.ReserveRest
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {a h u v w : Fin 13}

def fork (S : Family) (a x u w z y v : Fin 13) :=
    insert ({y,v} : Line) (insert ({z,y} : Line) (insert ({w,z} : Line)
      (insert ({x,u} : Line) (insert ({a,x} : Line) S))))

theorem plus (A : Family) (p : Fin 13) (L : Line) (n) (bound : (atPt A p).card ≤ n) :
    (atPt (insert L A) p).card ≤ n+1 := by
  rw [atPt,filter_insert]
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right bound 1)
  · exact bound.trans (Nat.le_succ n)

theorem fork_paint (ok : Six S) (da : (atPt S a).card ≤ 3) (dw : (atPt S w).card ≤ 3)
    (dy : (atPt S y).card ≤ 2) (dz : (atPt S z).card ≤ 2) (dx : (atPt S x).card ≤ 2)
    (du : (atPt S u).card ≤ 2) (dv : (atPt S v).card ≤ 2)
    (ya : y ≠ a) (za : z ≠ a) (ua : u ≠ a) (av : a ≠ v) (aw : a ≠ w)
    (zy : z ≠ y) (xy : x ≠ y) (uy : u ≠ y) (yv : y ≠ v) (yw : y ≠ w)
    (xz : x ≠ z) (uz : u ≠ z) (zv : z ≠ v)
    (ux : u ≠ x) (xv : x ≠ v) (xw : x ≠ w) (uv : u ≠ v) (uw : u ≠ w) (wv : w ≠ v) :
    Six (fork S a x u w z y v) := by
  have one := add_pair (x:=a) (y:=x) ok (by omega)
  have two := add_pair (x:=x) (y:=u) one (by
    have le := plus S x {a,x} 2 dx
    have eq : atPt (insert {a,x} S) u = atPt S u := by simp [atPt,filter_insert,ua,ux]
    rw [eq]; omega)
  let B := insert ({x,u} : Line) (insert ({a,x} : Line) S)
  have same (p : Fin 13) (pa : p ≠ a) (px : p ≠ x) (pu : p ≠ u) : atPt B p = atPt S p := by
    simp [B,atPt,filter_insert,pa,px,pu]
  have three' := add_pair (x:=w) (y:=z) two (by
    change (atPt B w).card + (atPt B z).card < 6
    rw [same w aw.symm xw.symm uw.symm,same z za xz.symm uz.symm]; omega)
  let C := insert ({w,z} : Line) B
  have sameC (p : Fin 13) (pa : p ≠ a) (px : p ≠ x) (pu : p ≠ u)
      (pw : p ≠ w) (pz : p ≠ z) : atPt C p = atPt S p := by
    rw [← same p pa px pu]
    simp [C,atPt,filter_insert,pw,pz]
  have four := add_pair (x:=z) (y:=y) three' (by
    change (atPt C z).card + (atPt C y).card < 6
    have le : (atPt C z).card ≤ 3 := plus B z {w,z} 2 (by rw [same z za xz.symm uz.symm]; exact dz)
    rw [sameC y ya xy.symm uy.symm yw zy.symm]; omega)
  apply add_pair four
  have le := plus C y {z,y} 2 (by rw [sameC y ya xy.symm uy.symm yw zy.symm]; exact dy)
  change (atPt (insert {z,y} C) y).card + (atPt (insert {z,y} C) v).card < 6
  have sameV : atPt (insert {z,y} C) v = atPt C v := by simp [atPt,filter_insert,zv.symm,yv.symm]
  rw [sameV,sameC v av.symm xv.symm uv.symm wv.symm zv.symm]
  omega

theorem helpers_five (lin : Linear Q) (b : Balanced Q)
    (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (yx : y ∈ support Q x) (zx : z ∈ support Q x) (xx : x ∈ support Q x) :
    5 ≤ (helpers Q x).card := by
  have sub : ({x,y,z} : Line) ⊆ support Q x \ normal Q := by
    refine insert_subset (mem_sdiff.mpr ⟨xx,?_⟩) (insert_subset (mem_sdiff.mpr ⟨yx,?_⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨zx,?_⟩)))
    · simp [normal,dx]
    · simp [normal,dy]
    · simp [normal,dz]
  have ge := card_le_card sub
  rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at ge
  have e := card_sdiff_add_card_inter (support Q x) (normal Q)
  rw [inter_comm,support_size lin x (by omega),dx] at e
  have d := card_sdiff_add_card_inter (normal Q) (support Q x)
  rw [seven b] at d
  unfold helpers
  omega
end EFL13M33Three.Outside.Regular.Reserve
