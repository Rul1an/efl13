module
public import EFL13.M33Three.ReciprocalCentreFinite
public import EFL13.M33Three.ReciprocalCentreMass
public import EFL13.M33Three.ReciprocalCentreCount
public import EFL13.M33Three.ReciprocalCentrePoint
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset
set_option maxHeartbeats 9600000

theorem windowFour {Q : Family} (lin : Linear Q) (t : count Q 3 = 19) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ goodFour := by
  by_contra no
  let A : Line := univ.filter (fun p => degree Q p = 6)
  let B : Line := univ.filter (fun p => degree Q p = 5)
  let C : Line := univ.filter (fun p => degree Q p = 4)
  let L : Line := univ.filter (fun p => degree Q p ≤ 3)
  have a (p) : p ∈ A ↔ degree Q p = 6 := by simp [A]
  have b (p) : p ∈ B ↔ degree Q p = 5 := by simp [B]
  have c (p) : p ∈ C ↔ degree Q p = 4 := by simp [C]
  have l (p) : p ∈ L ↔ degree Q p ≤ 3 := by simp [L]
  have six (p) (hp : p ∈ A) := (a p).mp hp
  have x := centreUniform A 6 six
  have y := centreUniform B 5 (fun p m => (b p).mp m)
  have z := centreUniform C 4 (fun p m => (c p).mp m)
  have ac := centreCross lin A C (disjoint_left.mpr fun p hp m =>
    (by have := six p hp; have := (c p).mp m; omega)) six
  have al := centreCross lin A L (disjoint_left.mpr fun p hp m =>
    (by have := six p hp; have := (l p).mp m; omega)) six
  have ab := centreCross lin A B (disjoint_left.mpr fun p hp m =>
    (by have := six p hp; have := (b p).mp m; omega)) six
  have bound := centrePairs lin B
  obtain ⟨eq,lim,lo,_⟩ := centreCount lin t A B C L a b c l
  have point := centrePoint lin t A B C L a b c l no
  have i := sum_le_sum (s:=tri Q) (fun T h => (point T h).1)
  have j := sum_le_sum (s:=tri Q) (fun T h => (point T h).2.1)
  have k := sum_le_sum (s:=tri Q) (fun T h => (point T h).2.2.1)
  have r := sum_le_sum (s:=tri Q) (fun T h => (point T h).2.2.2)
  change (tri Q).card = 19 at t
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,t,x,y,z,al,ab,ac] at i j k r
  exact finite19 _ _ _ _ eq lim eq lo i j (k.trans (Nat.add_le_add_left bound _)) r

end EFL13M33Three.Outside
