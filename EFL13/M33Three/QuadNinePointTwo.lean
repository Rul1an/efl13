module
public import EFL13.M33Three.QuadNineFour3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Cells
theorem Quad.pivotTwo (S : Quad F L) (n : (outer F L).card = 2)
    {x : Point} (two : 2 ≤ deg (outer F L) x) :
    ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧ σ x = 0 ∧
      send σ (outer F L) = model left3 := by
  obtain ⟨A,i,B,j,d⟩ := one_lt_card.mp (show 1 < (thru (outer F L) x).card from two)
  obtain ⟨a,xa⟩ := mem_thru.mp i
  obtain ⟨b,xb⟩ := mem_thru.mp j
  have sub : ({A,B} : Finset Line) ⊆ outer F L := by
    intro D m
    rcases mem_insert.mp m with rfl|u
    · exact a
    · exact (mem_singleton.mp u).symm ▸ b
  have eq : outer F L = {A,B} := (eq_of_subset_of_card_le sub (by rw [n];simp [d])).symm
  have ab := S.g.linear A (mem_filter.mp (mem_filter.mp a).1).1 B (mem_filter.mp (mem_filter.mp b).1).1 d
  have one : (A ∩ B).card = 1 := le_antisymm ab (card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)
  obtain ⟨σ,sy,sa,sb,_⟩ := Cells.rename (exteriorSub a) (exteriorSub b)
    (empty_subset (outside L)) (show left3 ⊆ firstNine by decide +kernel)
    (show right3 ⊆ firstNine by decide +kernel) (empty_subset firstNine)
    (S.nine.trans (by decide +kernel)) ((mem_filter.mp a).2.trans (by decide +kernel))
    ((mem_filter.mp b).2.trans (by decide +kernel)) rfl (one.trans (by decide +kernel))
    (by simp) (by simp) (by simp)
  refine ⟨σ,sy,?_,?_⟩
  · have j : σ x ∈ left3 ∩ right3 :=
      mem_inter.mpr ⟨sa ▸ mem_map_of_mem σ xa,sb ▸ mem_map_of_mem σ xb⟩
    rw [show left3 ∩ right3 = ({0} : Line) by decide +kernel] at j
    exact mem_singleton.mp j
  · rw [eq]
    simp only [send,image_insert,image_singleton,sa,sb]
    decide +kernel

theorem Quad.fullTwo (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 2)
    (a : Point) (ha : a ∈ L) : r F L a = 4 := by
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have bd : (∑ y ∈ L.erase a, r F L y) ≤ ∑ _y ∈ L.erase a, 4 :=
    sum_le_sum fun y m => (S.row y (mem_erase.mp m).2).1
  rw [sum_const,card_erase_of_mem ha,S.four,smul_eq_mul] at bd
  rw [← add_sum_erase L _ ha] at rows
  rw [S.tally] at total
  have := (S.row a ha).1
  omega
theorem Quad.shelfTwo (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 2)
    (bank : Bank3 left3) (hub : Hub F L) : Shelf F L := by
  obtain ⟨x,_,two,_,gap,_⟩ := hub
  obtain ⟨σ,y,z,t⟩ := S.pivotTwo n two
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sizes (i : Fin 4) : (R i).card = 4 := by
    unfold R
    rw [send_size,P.size S,S.fullTwo total n _ (P.anchor i).property]
  have sub (i : Fin 4) : R i ⊆ net firstNine (model left3) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y,← t]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg (model left3) 0 := by
    rw [← t,← z,deg_send]
    simp only [R,support_send]
    exact lt_of_le_of_lt (S.usedRows P x) gap
  obtain ⟨c,w,k⟩ := bank R rows sizes sub dis bound
  rw [← y,← t] at w
  refine ⟨_,8,pullWorks w,?_⟩
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f


theorem Quad.byTwo (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 2)
    (bank : Bank3 left3) : Colorable F := by
  by_contra fail
  rcases S.lanes fail with lo | hub
  · have := lo.1
    omega
  · exact fail (S.fromShelf (fun a h => (S.fullTwo total n a h).symm ▸ (by decide : 3 ≤ 4))
      (S.shelfTwo total n bank hub))
end EFL13M33Three.QuadNine
