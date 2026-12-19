module
public import EFL13.M33Three.FlatCutReady
public import EFL13.M33Three.FlatCutAux
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {z a u v w : Fin 13}

theorem finite_elsewhere {p : Fin 13} (px : p ≠ x) (py : p ≠ y) (S : Family) :
    atPt (insert {x,y} S) p = atPt S p := by simp [atPt,filter_insert,px,py]

theorem Setup.branch (s : Setup Q x y z a T) (d : Data Q) (f : FourLow Q)
    (cov : Covers Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (pyz : ({y,z} : Line) ∈ pairs Q) : Colorable Q := by
  obtain ⟨U,hu,xu,yu⟩ := s.edge
  have n := two_helpers d f s.dx s.dy s.xy hu xu yu
  obtain ⟨u,uh⟩ := card_pos.mp (show 0 < (helpers Q x).card by omega)
  obtain ⟨du,_,pu⟩ := give d.lin cov (fun L l => by have := sizes L l; omega) hu xu uh
  have out {p} (dp : degree Q p = 2) : p ≠ u := by grind
  let R := (tri Q).erase T
  have small (p) (dp : degree Q p = 2) : (atPt R p).card ≤ 2 := (smaller T Q p).trans dp.le
  have one := add_pair (x:=x) (y:=u) s.ok (by
    have := small x s.dx
    have := (smaller T Q u).trans du.le
    change (atPt R x).card + _ < 6
    omega)
  let B := insert ({x,u} : Line) R
  have aa : (atPt B a).card = 1 := by unfold B; rw [finite_elsewhere s.ax (out s.da)]; exact s.one
  have two := add_pair (x:=a) (y:=x) one (by
    have := plus R x {x,u} 2 (small x s.dx)
    change (atPt B a).card + (atPt (insert {x,u} R) x).card < 6
    omega)
  have leaves {p} (pa : p ≠ a) (px : p ≠ x) (dp : degree Q p = 2) :
      (atPt (insert {a,x} B) p).card ≤ 2 := by
    unfold B
    rw [finite_elsewhere pa px,finite_elsewhere px (out dp)]
    exact small p dp
  have six := tri_add two (plus B a {a,x} 1 aa.le) (leaves s.ay.symm s.xy.symm s.dy)
    (leaves s.az.symm s.xz.symm s.dz)
  apply s.finish d f sizes six _ _ _ _ (out s.dx) s.yz s.yz.symm (out s.da) s.az s.ay pu pyz
    (by rw [pair_comm]; exact pyz)
  all_goals first | (intro L hl; simp [hl]) | simp [pair_comm]
end EFL13M33Three.Outside.Regular.FlatCut
