module
public import EFL13.M33Three.FlatCutShape
public import EFL13.M33Three.FlatCutPaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {a b u v e : Fin 13}

theorem three_saved (a b v e : Fin 13) (ab : a ≠ b) (av : a ≠ v)
    (bv : b ≠ v) (be : b ≠ e) (ve : v ≠ e)
    (pb : ({a,b} : Line) ∈ pairs Q) (pv : ({a,v} : Line) ∈ pairs Q)
    (pe : ({a,e} : Line) ∈ pairs Q) (sb : ({a,b} : Line) ∈ S)
    (sv : ({a,v} : Line) ∈ S) (se : ({a,e} : Line) ∈ S) :
    3 ≤ (atPt (pairs Q ∩ S) a).card := by
  have diff {r t : Fin 13} (ar : a ≠ r) (rt : r ≠ t) : ({a,r} : Line) ≠ {a,t} := by
    intro eq
    have hh : r ∈ ({a,t} : Line) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [ar.symm,rt] at hh
  have hit {r} (p : ({a,r} : Line) ∈ pairs Q) (s : ({a,r} : Line) ∈ S) :
      ({a,r} : Line) ∈ atPt (pairs Q ∩ S) a := mem_filter.mpr ⟨mem_inter.mpr ⟨p,s⟩,by simp⟩
  have le := card_le_card (insert_subset (hit pb sb)
    (insert_subset (hit pv sv) (singleton_subset_iff.mpr (hit pe se))))
  rwa [card_insert_of_notMem (by simp [diff ab bv,diff ab be]),card_pair (diff av ve)] at le

theorem square_saved (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v)
    (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v) (be : b ≠ e) (ve : v ≠ e)
    (p1 : ({a,b} : Line) ∈ pairs Q) (p2 : ({b,u} : Line) ∈ pairs Q)
    (p3 : ({u,v} : Line) ∈ pairs Q) (p4 : ({v,a} : Line) ∈ pairs Q)
    (pe : ({a,e} : Line) ∈ pairs Q) (S : Family) :
    let n := fun p => (atPt (pairs Q ∩ square (insert {a,e} S) a b u v) p).card
    3 ≤ n a ∧ 2 ≤ n b ∧ 2 ≤ n u ∧ 2 ≤ n v := by
  dsimp only
  refine ⟨three_saved a b v e ab av bv be ve p1 (by rwa [pair_comm]) pe ?_ ?_ ?_,
    two_saved b u a bu au.symm p2 (by rwa [pair_comm]) ?_ ?_,
    two_saved u v b uv bv.symm p3 (by rwa [pair_comm]) ?_ ?_,
    two_saved v a u av.symm au p4 (by rwa [pair_comm]) ?_ ?_⟩
  all_goals simp [square,pair_comm]

theorem square_six (d : Data Q) (ht : T ∈ tri Q) (ok : Six ((tri Q).erase T))
    (atT : a ∈ T) (da : degree Q a = 2) (db : degree Q b = 2)
    (du : degree Q u = 2) (dv : degree Q v = 2) (de : degree Q e ≠ 2)
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v)
    (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v) :
    Six (square (insert {a,e} ((tri Q).erase T)) a b u v) := by
  let R := (tri Q).erase T
  have le (p) : (atPt R p).card ≤ degree Q p := card_le_card (filter_subset_filter _ (erase_subset _ _))
  have small : (atPt R a).card ≤ 1 := by
    have eq : atPt R a = (atPt (tri Q) a).erase T := by ext; simp [R,atPt]; tauto
    rw [eq,card_erase_of_mem (show T ∈ atPt (tri Q) a from mem_filter.mpr ⟨ht,atT⟩)]
    change degree Q a - 1 ≤ 1
    omega
  have other {p} (dp : degree Q p = 2) (ap : a ≠ p) :
      (atPt (insert {a,e} R) p).card ≤ 2 := by
    have pe : p ≠ e := by grind
    have eq : atPt (insert {a,e} R) p = atPt R p := by simp [atPt,filter_insert,ap.symm,pe]
    rw [eq]
    exact (le p).trans dp.le
  have both : (atPt R a).card + (atPt R e).card < 6 := by
    have := (le e).trans (d.top e)
    omega
  exact square_ok (add_pair ok both) ab au av bu bv uv (plus R a {a,e} 1 small)
    (other db ab) (other du au) (other dv av)
end EFL13M33Three.Outside.Regular.FlatCut
