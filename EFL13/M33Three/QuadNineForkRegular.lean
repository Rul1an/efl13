module
public import EFL13.M33Three.QuadNineForkReserve
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem uniqueGap (v : i ≠ 3) (a : x ∈ B.gap i) (b : y ∈ B.gap i) : x = y :=
  card_le_one.mp (show (B.gap i).card ≤ 1 by rw [B.gapCard,ite_eq_right v]) x a y b

theorem badLine {j : Fin 4} (m : j ∈ B.bad x) :
    ∃ M ∈ outer F L, B.H M = j ∧ ∀ y, j ∈ B.bad y → y ∈ M := by
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  have g := (mem_thru.mp h).1
  refine ⟨M,g,rfl,?_⟩
  intro y u
  obtain ⟨N,n,r⟩ := mem_image.mp u
  obtain ⟨t,a⟩ := mem_thru.mp n
  exact B.pin t g r ▸ a

theorem badInter (x y : Point) (ne : x ≠ y) : (B.bad x ∩ B.bad y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a m b n
  obtain ⟨g,h⟩ := mem_inter.mp m
  obtain ⟨j,k⟩ := mem_inter.mp n
  obtain ⟨M,t,q,w⟩ := B.badLine g
  obtain ⟨N,u,r,z⟩ := B.badLine j
  have d := B.S.g.eq (mem_filter.mp (mem_filter.mp t).1).1
    (mem_filter.mp (mem_filter.mp u).1).1 ne (w x g) (w y h) (z x j) (z y k)
  exact q.symm.trans ((congrArg B.H d).trans r)

theorem other (ne : x ≠ y) (fail : ¬B.regular x) : B.regular y := by
  have holes : (B.longRows x).card + (B.longRows y).card ≤ 3 := by
    have d : Disjoint (B.longRows x) (B.longRows y) := by
      refine disjoint_left.mpr ?_
      intro i m n
      exact ne (B.uniqueGap (mem_erase.mp m).1 (mem_filter.mp (mem_erase.mp m).2).2
        (mem_filter.mp (mem_erase.mp n).2).2)
    rw [← card_union_of_disjoint d]
    have sub : B.longRows x ∪ B.longRows y ⊆ univ.erase 3 := by
      intro i h
      rcases mem_union.mp h with m|m <;> exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_univ _⟩
    exact (card_le_card sub).trans (by decide)
  have size := B.badInter x y ne
  have eq := card_union_add_card_inter (B.bad x) (B.bad y)
  have ub : (B.bad x ∪ B.bad y).card ≤ 3 := by
    have sub (z) : B.bad z ⊆ (outer F L).image B.H :=
      image_subset_image (fun _ m => (mem_thru.mp m).1)
    exact (card_le_card (union_subset (sub x) (sub y))).trans (card_image_le.trans B.three.le)
  rw [B.badSize,B.badSize] at eq
  unfold regular at fail ⊢
  exact singleTight (d := deg (outer F L) x) holes (by omega) (by omega)

open scoped Classical in
theorem enough (U : Finset Point) : U.card ≤ (U.filter B.regular).card + 1 := by
  have few : (U.filter (fun x => ¬ B.regular x)).card ≤ 1 :=
    card_le_one.mpr fun _ m _ n => by
      by_contra v
      exact (mem_filter.mp n).2 (B.other v (mem_filter.mp m).2)
  have eq := card_filter_add_card_filter_not (s := U) B.regular
  omega

end Setup
end EFL13M33Three.QuadNine.Fork
