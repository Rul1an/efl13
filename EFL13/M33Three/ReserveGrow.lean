module
public import EFL13.M33Three.ReserveSeat
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

variable {a d e f u v p : Fin 13}
def grow (A : Family) (x a d : Fin 13) := insert ({x,a} : Line) (insert ({x,d} : Line) A)

theorem unchanged (px : p ≠ x) (pa : p ≠ a) (pd : p ≠ d) :
    atPt (grow A x a d) p = atPt A p := by
  simp [grow,atPt,filter_insert,px,pa,pd]

theorem grow_ok (ok : Six A) (dx : (atPt A x).card ≤ 2) (dd : (atPt A d).card ≤ 3)
    (du : (atPt A u).card ≤ 2) (ux : u ≠ x) (ud : u ≠ d) : Six (grow A x u d) := by
  have one := add_pair (x:=x) (y:=d) ok (by omega)
  apply add_pair one
  have eq : atPt (insert {x,d} A) u = atPt A u := by simp [atPt,filter_insert,ux,ud]
  have bd := plus A x {x,d} 2 dx
  rw [eq]
  omega

def sixEdges (A : Family) (x y z a d e f u v : Fin 13) :=
    grow (grow (grow A x a d) y v e) z u f

theorem six_ok (ok : Flex A x a)
    (dx : (atPt A x).card ≤ 2) (dy : (atPt A y).card ≤ 2) (dz : (atPt A z).card ≤ 2)
    (dd : (atPt A d).card ≤ 3) (de : (atPt A e).card ≤ 3) (df : (atPt A f).card ≤ 3)
    (du : (atPt A u).card ≤ 2) (dv : (atPt A v).card ≤ 2)
    (yx : y ≠ x) (ya : y ≠ a) (yd : y ≠ d) (ex : e ≠ x) (ea : e ≠ a) (ed : e ≠ d)
    (vx : v ≠ x) (va : v ≠ a) (vd : v ≠ d) (vy : v ≠ y) (ve : v ≠ e)
    (zx : z ≠ x) (za : z ≠ a) (zd : z ≠ d) (zy : z ≠ y) (zv : z ≠ v) (ze : z ≠ e)
    (fx : f ≠ x) (fa : f ≠ a) (fd : f ≠ d) (fy : f ≠ y) (fv : f ≠ v) (fe : f ≠ e)
    (ux : u ≠ x) (ua : u ≠ a) (ud : u ≠ d) (uy : u ≠ y) (uv : u ≠ v) (ue : u ≠ e)
    (uz : u ≠ z) (uf : u ≠ f) : Six (sixEdges A x y z a d e f u v) := by
  have one : Six (grow A x a d) := spend ok dx dd
  have two : Six (grow (grow A x a d) y v e) := by
    apply grow_ok one _ _ _ vy ve
    · rwa [unchanged yx ya yd]
    · rwa [unchanged ex ea ed]
    · rwa [unchanged vx va vd]
  apply grow_ok two _ _ _ uz uf
  · rwa [unchanged zy zv ze,unchanged zx za zd]
  · rwa [unchanged fy fv fe,unchanged fx fa fd]
  · rwa [unchanged uy uv ue,unchanged ux ua ud]
end EFL13M33Three.Outside.Regular.Reserve
