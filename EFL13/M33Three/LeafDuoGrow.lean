module
public import EFL13.M33Three.LeafDuoMenu
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

variable {u v w r s : P}
def Can (H : Family) := ∃ f : Line → C, Valid H f

theorem grow (h : Can H) (bound : d H x + d H y ≤ 5) : Can (insert {x,y} H) := by
  by_cases m : ({x,y} : Line) ∈ H
  · rwa [insert_eq_of_mem m]
  obtain ⟨f,hf⟩ := h
  obtain ⟨b,hb,_⟩ := Walk.paint f hf m (by omega)
  exact ⟨b,hb⟩

theorem up (H : Family) (x y p : P) :
    d (insert {x,y} H) p ≤ d H p + if p = x ∨ p = y then 1 else 0 := by
  by_cases m : ({x,y} : Line) ∈ H
  · rw [insert_eq_of_mem m]; omega
  exact (Walk.inc m p).le

def pack (x y a b r s w : P) : Family :=
  {{x,w},{x,y},{x,s},{y,a},{y,r},{a,b}}

theorem start (six : Six (tri Q)) : Can (tri Q) := by
  obtain ⟨c,ok⟩ := six
  refine ⟨c,?_⟩
  intro p T m V n h
  obtain ⟨i,j⟩ := mem_filter.mp m
  obtain ⟨l,o⟩ := mem_filter.mp n
  exact by_contra fun neq => ok T i V l neq ⟨p,mem_inter.mpr ⟨j,o⟩⟩ h

set_option maxHeartbeats 600000 in
theorem growSix (six : Six (tri Q)) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2) (dr : degree Q r = 2)
    (ds : degree Q s = 2) (dw : degree Q w = 2)
    (xy : x ≠ y) (ar : a ≠ r) (wa : w ≠ a) (wb : w ≠ b) (wr : w ≠ r) (ws : w ≠ s) :
    Can (pack x y a b r s w ∪ tri Q) := by
  have xa : x ≠ a := by rintro rfl; omega
  have xb : x ≠ b := by rintro rfl; omega
  have xr : x ≠ r := by rintro rfl; omega
  have ya : y ≠ a := by rintro rfl; omega
  have yb : y ≠ b := by rintro rfl; omega
  have ys : y ≠ s := by rintro rfl; omega
  have wx : w ≠ x := by rintro rfl; omega
  have wy : w ≠ y := by rintro rfl; omega
  have sy := ys.symm
  have yx := xy.symm
  change d (tri Q) x = 1 at dx
  change d (tri Q) y = 1 at dy
  change d (tri Q) a = 2 at da
  change d (tri Q) b = 2 at db
  change d (tri Q) r = 2 at dr
  change d (tri Q) s = 2 at ds
  change d (tri Q) w = 2 at dw
  let H := tri Q
  let H1 := insert ({a,b} : Line) H
  let H2 := insert ({y,r} : Line) H1
  let H3 := insert ({y,a} : Line) H2
  let H4 := insert ({x,s} : Line) H3
  have first := grow (x:=a) (y:=b) (start six) (by omega)
  have f1 (p) : d H1 p ≤ d (tri Q) p + (if p = a ∨ p = b then 1 else 0) := up H a b p
  have second := grow (x:=y) (y:=r) first (by
    change d H1 y + d H1 r ≤ 5
    have := f1 y
    have := f1 r
    grind only)
  have f2 (p) : d H2 p ≤ d H1 p + (if p = y ∨ p = r then 1 else 0) := up H1 y r p
  have third := grow (x:=y) (y:=a) second (by
    change d H2 y + d H2 a ≤ 5
    have := f1 y; have := f1 a
    have := f2 y; have := f2 a
    grind only)
  have f3 (p) : d H3 p ≤ d H2 p + (if p = y ∨ p = a then 1 else 0) := up H2 y a p
  have fourth := grow (x:=x) (y:=s) third (by
    change d H3 x + d H3 s ≤ 5
    have := f1 x; have := f2 x; have := f3 x
    have := f1 s; have := f2 s; have := f3 s
    grind only)
  have f4 (p) : d H4 p ≤ d H3 p + (if p = x ∨ p = s then 1 else 0) := up H3 x s p
  have fifth := grow (x:=x) (y:=y) fourth (by
    change d H4 x + d H4 y ≤ 5
    have := f1 x; have := f2 x; have := f3 x; have := f4 x
    have := f1 y; have := f2 y; have := f3 y; have := f4 y
    grind only)
  simp only [pack,insert_union,singleton_union]
  apply grow fifth
  have := f1 x; have := f2 x; have := f3 x; have := f4 x
  have := f1 w; have := f2 w; have := f3 w; have := f4 w
  have := up H4 x y x; have := up H4 x y w
  change d (insert {x,y} H4) x + d (insert {x,y} H4) w ≤ 5
  grind only

end Duo
end EFL13M33Three.Outside.Regular.Leaf
