module
public import EFL13.M33Three.ReserveFork
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {v h : Fin 13}

theorem alternative (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (b : Balanced Q) (sub : S ⊆ tri Q) (crit : Critical S) (same : high S = high Q)
    (hh : h ∈ high Q) (alone : Alone Q T h) (vt : v ∈ T) (dv : degree Q v = 3)
    (dy : degree Q y = 2) (dz : degree Q z = 2) (sy : degree S y ≤ 1) (sz : degree S z ≤ 1)
    (yz : y ≠ z) (pair : ({y,z} : Line) ∈ pairs Q) :
    ({y,v} : Line) ∈ pairs Q ∨ ({z,v} : Line) ∈ pairs Q := by
  by_contra! no
  have yv : y ≠ v := by grind
  have zv : z ≠ v := by grind
  obtain ⟨A,ha,ya,va⟩ := bad_pair lin cov cap yv no.1
  obtain ⟨B,hb,zb,vb⟩ := bad_pair lin cov cap zv no.2
  have ne : A ≠ B := by
    rintro rfl
    exact (forced_pair lin cov yz).mp (mem_filter.mp pair).1
      ⟨A,(mem_filter.mp ha).1,ya,zb,(mem_filter.mp ha).2.ge⟩
  have top (p) := (deg_mono sub p).trans (b.upper p)
  have bd := deg_mono sub v
  have na : A ∉ S := by
    intro a
    have := score lin sub crit a ya va yv top
    omega
  have nb : B ∉ S := by
    intro c
    have := score lin sub crit c zb vb zv top
    omega
  have inc : insert A (insert B (atPt S v)) ⊆ atPt (tri Q) v :=
    insert_subset (mem_filter.mpr ⟨ha,va⟩) (insert_subset (mem_filter.mpr ⟨hb,vb⟩)
      (filter_subset_filter _ sub))
  have le := card_le_card inc
  rw [card_insert_of_notMem (by simp [ne,atPt,na]),card_insert_of_notMem (by simp [atPt,nb])] at le
  have small : degree S v ≤ 1 := by
    rw [degree,tri_sub sub]
    change (atPt S v).card ≤ 1
    change (atPt (tri Q) v).card = 3 at dv
    omega
  exact excludes lin b sub crit same small hh alone vt
end EFL13M33Three.Outside.Regular.Reserve
