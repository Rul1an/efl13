module
public import EFL13.M33Three.LastRoute
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def more (S : Family) (x y a b u v p q : Fin 13) :=
    insert ({x,a} : Line) (insert ({x,p} : Line) (insert ({b,q} : Line)
      (insert ({x,u} : Line) (insert ({y,v} : Line) S))))

set_option maxHeartbeats 850000 in
theorem Route.paint (r : Route Q T x y a b u v w)
    (ord : (p = y ∧ q = w) ∨ (p = w ∧ q = y)) :
    Six (more ((tri Q).erase T) x y a b u v p q) := by
  let L := (tri Q).erase T
  have dx := r.dx
  have dy := r.dy
  have da := r.da
  have db := r.db
  have du := r.du
  have dv := r.dv
  have dw := r.dw
  have xy := r.xy
  have ab := r.ab
  have ua := r.ua
  have ub := r.ub
  have va := r.va
  have vb := r.vb
  have wa := r.wa
  have wb := r.wb
  have uv := r.uv
  have uw := r.uw
  have vw := r.vw
  have ma : (atPt L a).card ≤ 2 := before r.ht r.atT da
  have mb : (atPt L b).card ≤ 2 := before r.ht r.bt db
  have mx : (atPt L x).card ≤ 1 := (smaller T Q x).trans dx.le
  have my : (atPt L y).card ≤ 2 := (smaller T Q y).trans dy.le
  have mu : (atPt L u).card ≤ 3 := (smaller T Q u).trans du.le
  have mv : (atPt L v).card ≤ 3 := (smaller T Q v).trans dv.le
  have mw : (atPt L w).card ≤ 3 := (smaller T Q w).trans dw.le
  let A := insert ({y,v} : Line) L
  let B := insert ({x,u} : Line) A
  let C := insert ({b,q} : Line) B
  have one : Six A := add_pair r.six (by omega)
  have ax : (atPt A x).card ≤ 1 := by unfold A; rwa [finite_elsewhere xy (by grind)]
  have two : Six B := by
    apply add_pair one
    have au : (atPt A u).card ≤ 3 := by unfold A; rwa [finite_elsewhere (by grind) uv]
    omega
  have by' : (atPt B y).card ≤ 3 := by
    unfold B
    rw [finite_elsewhere xy.symm (by grind)]
    exact plus L y {y,v} 2 my
  have bw : (atPt B w).card ≤ 3 := by
    unfold B A
    rwa [finite_elsewhere (by grind) uw.symm,finite_elsewhere (by grind) vw.symm]
  have bb : (atPt B b).card ≤ 2 := by
    unfold B A
    rwa [finite_elsewhere (by grind) ub.symm,finite_elsewhere (by grind) vb.symm]
  have three' : Six C := add_pair two (by
    have bq : (atPt B q).card ≤ 3 := by rcases ord with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
    omega)
  have cx : (atPt C x).card ≤ 2 := by
    unfold C
    rw [finite_elsewhere (by grind) (by grind)]
    exact plus A x {x,u} 1 ax
  have cp : (atPt C p).card ≤ 3 := by
    unfold C
    rw [finite_elsewhere (by grind) (by grind)]
    rcases ord with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have four' := add_pair (x:=x) (y:=p) three' (by omega)
  apply add_pair four'
  have lhs := plus C x {x,p} 2 cx
  have rhs : (atPt (insert {x,p} C) a).card ≤ 2 := by
    unfold C B A
    rwa [finite_elsewhere (by grind) (by grind),finite_elsewhere ab (by grind),
      finite_elsewhere (by grind) ua.symm,finite_elsewhere (by grind) va.symm]
  omega
end EFL13M33Three.Outside.Regular.Last
