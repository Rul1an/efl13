module
public import EFL13.M33Three.ReserveFind
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {a h u v w : Fin 13}

def chain (S : Family) (a y z x u v w : Fin 13) :=
  insert ({x,u} : Line) (insert ({z,x} : Line) (insert ({y,z} : Line)
    (insert ({a,y} : Line) (insert ({v,w} : Line) S))))

theorem path (ok : Six S) (da : (atPt S a).card ≤ 3) (dw : (atPt S w).card ≤ 3)
    (dy : (atPt S y).card ≤ 2) (dz : (atPt S z).card ≤ 2) (dx : (atPt S x).card ≤ 2)
    (du : (atPt S u).card ≤ 2) (dv : (atPt S v).card ≤ 2)
    (za : z ≠ a) (xa : x ≠ a) (ua : u ≠ a) (av : a ≠ v) (aw : a ≠ w)
    (zy : z ≠ y) (xy : x ≠ y) (uy : u ≠ y) (yv : y ≠ v) (yw : y ≠ w)
    (xz : x ≠ z) (uz : u ≠ z) (zv : z ≠ v) (zw : z ≠ w)
    (ux : u ≠ x) (xv : x ≠ v) (xw : x ≠ w) (uv : u ≠ v) (uw : u ≠ w) :
    Six (chain S a y z x u v w) := by
  have grow (B : Family) (L : Line) (p : Fin 13) : (atPt (insert L B) p).card ≤ (atPt B p).card + 1 := by
    rw [atPt,filter_insert]
    split
    · exact card_insert_le _ _
    · exact Nat.le_succ _
  have one := add_pair (x:=v) (y:=w) ok (by omega)
  let A := insert ({v,w} : Line) S
  have same (p : Fin 13) (pv : p ≠ v) (pw : p ≠ w) : atPt A p = atPt S p := by
    simp [A,atPt,filter_insert,pv,pw]
  have two := add_pair (x:=a) (y:=y) one (by
    change (atPt A a).card + (atPt A y).card < 6
    rw [same a av aw,same y yv yw]; omega)
  let B := insert ({a,y} : Line) A
  have sameB (p : Fin 13) (pa : p ≠ a) (py : p ≠ y) : atPt B p = atPt A p := by
    simp [B,atPt,filter_insert,pa,py]
  have three' := add_pair (x:=y) (y:=z) two (by
    change (atPt B y).card + (atPt B z).card < 6
    have le : (atPt B y).card ≤ (atPt A y).card + 1 := grow _ _ _
    rw [same y yv yw] at le
    rw [sameB z za zy,same z zv zw]; omega)
  let C := insert ({y,z} : Line) B
  have sameC (p : Fin 13) (py : p ≠ y) (pz : p ≠ z) : atPt C p = atPt B p := by
    simp [C,atPt,filter_insert,py,pz]
  have four := add_pair (x:=z) (y:=x) three' (by
    change (atPt C z).card + (atPt C x).card < 6
    have le : (atPt C z).card ≤ (atPt B z).card + 1 := grow _ _ _
    rw [sameB z za zy,same z zv zw] at le
    rw [sameC x xy xz,sameB x xa xy,same x xv xw]; omega)
  apply add_pair four
  have le := grow C {z,x} x
  rw [sameC x xy xz,sameB x xa xy,same x xv xw] at le
  have eq : atPt (insert {z,x} C) u = atPt C u := by simp [atPt,filter_insert,uz,ux]
  change (atPt (insert {z,x} C) x).card + (atPt (insert {z,x} C) u).card < 6
  rw [eq,sameC u uy uz,sameB u ua uy,same u uv uw]; omega

theorem two_saved (p q r : Fin 13) (pq : p ≠ q) (qr : q ≠ r)
    (a : ({p,q} : Line) ∈ pairs Q) (c : ({p,r} : Line) ∈ pairs Q)
    (ha : ({p,q} : Line) ∈ A) (hc : ({p,r} : Line) ∈ A) :
    2 ≤ (atPt (pairs Q ∩ A) p).card := by
  have ne : ({p,q} : Line) ≠ {p,r} := by
    intro e
    have h : q ∈ ({p,r} : Line) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [pq.symm,qr] at h
  have left : ({p,q} : Line) ∈ atPt (pairs Q ∩ A) p := mem_filter.mpr ⟨mem_inter.mpr ⟨a,ha⟩,by simp⟩
  have right : ({p,r} : Line) ∈ atPt (pairs Q ∩ A) p := mem_filter.mpr ⟨mem_inter.mpr ⟨c,hc⟩,by simp⟩
  have le := card_le_card (insert_subset left (singleton_subset_iff.mpr right))
  rwa [card_pair ne] at le
end EFL13M33Three.Outside.Regular.Reserve
