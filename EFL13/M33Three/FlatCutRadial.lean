module
public import EFL13.M33Three.FlatCutBranch
public import EFL13.M33Three.FlatCutHelpers
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {z a : Fin 13}

theorem Setup.radial (s : Setup Q x y z a T) (d : Data Q) (f : FourLow Q)
    (cov : Covers Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (m : ({x,y,z} : Line) ∈ tri Q) : Colorable Q := by
  obtain ⟨u,v,w,uv,uw,vw,du,dv,dw,pu,pv,pw⟩ :=
    s.helpers3 d f cov (fun L l => by have := sizes L l; omega) m
  have ne {p q} (dp : degree Q p = 2) (dq : degree Q q = 3) : p ≠ q := by grind
  let R := (tri Q).erase T
  let B := insert ({x,u} : Line) R
  let C := insert ({y,v} : Line) B
  let D := insert ({z,w} : Line) C
  have lo (p) (dp : degree Q p = 2) : (atPt R p).card ≤ 2 := (smaller T Q p).trans dp.le
  have hi (p) (dp : degree Q p = 3) : (atPt R p).card ≤ 3 := (smaller T Q p).trans dp.le
  have first : Six B := add_pair s.ok (by
    have := lo x s.dx
    have := hi u du
    omega)
  have by' : (atPt B y).card ≤ 2 := by
    unfold B
    rw [finite_elsewhere s.xy.symm (ne s.dy du)]
    exact lo _ s.dy
  have second : Six C := add_pair first (by
    have h : (atPt B v).card ≤ 3 := by
      unfold B
      rw [finite_elsewhere (ne s.dx dv).symm uv.symm]
      exact hi _ dv
    omega)
  have cz : (atPt C z).card ≤ 2 := by
    unfold C B
    rw [finite_elsewhere s.yz.symm (ne s.dz dv),finite_elsewhere s.xz.symm (ne s.dz du)]
    exact lo _ s.dz
  have third : Six D := add_pair second (by
    have h : (atPt C w).card ≤ 3 := by
      unfold C B
      rw [finite_elsewhere (ne s.dy dw).symm vw.symm,finite_elsewhere (ne s.dx dw).symm uw.symm]
      exact hi _ dw
    omega)
  have aa : (atPt D a).card = 1 := by
    unfold D C B
    rw [finite_elsewhere s.az (ne s.da dw),finite_elsewhere s.ay (ne s.da dv),
        finite_elsewhere s.ax (ne s.da du)]
    exact s.one
  have xx : (atPt D x).card ≤ 3 := by
    unfold D C
    rw [finite_elsewhere s.xz (ne s.dx dw),finite_elsewhere s.xy (ne s.dx dv)]
    exact plus R x {x,u} 2 (lo _ s.dx)
  have yy : (atPt D y).card ≤ 3 := by
    unfold D
    rw [finite_elsewhere s.yz (ne s.dy dw)]
    exact plus B y {y,v} 2 by'
  have zz : (atPt D z).card ≤ 3 := plus C z {z,w} 2 cz
  have saved : ({x,y,z} : Line) ∈ D := by
    have diff : ({x,y,z} : Line) ≠ T := by
      intro eq
      have := s.atT
      rw [← eq] at this
      simp [s.ax,s.ay,s.az] at this
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨diff,m⟩)))
  have six := star third aa saved xx yy zz
  apply s.finish d f sizes six _ _ _ _ (ne s.dx du) (ne s.dy dv) (ne s.dz dw)
    (ne s.da du) (ne s.da dv) (ne s.da dw) pu pv pw
  all_goals first | (intro L hl; simp [D,C,B,R,hl]) | simp [D,C,B]
end EFL13M33Three.Outside.Regular.FlatCut
