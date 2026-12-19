module
public import EFL13.M33Three.QuadNineTight
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13M33Three.Vacancy (doubleCount)
open EFL13Geometry (Family Linear count)

theorem Quad.dozen (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 12 ≤ (Anc F L).card) : Colorable F := by
  by_cases large : ∀ a ∈ L, 3 ≤ r F L a
  · exact S.disjointOuter large dis
  push Not at large
  obtain ⟨x,hx,weak⟩ := large
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have full : ∃ a ∈ L, 4 ≤ r F L a := by
    by_contra! h
    have le : (∑ y ∈ L.erase x, r F L y) ≤ ∑ _y ∈ L.erase x, 3 :=
      sum_le_sum fun y m => Nat.le_of_lt_succ (h y (mem_erase.mp m).2)
    rw [sum_const,card_erase_of_mem hx,S.four,smul_eq_mul] at le
    rw [← add_sum_erase L _ hx] at rows
    omega
  obtain ⟨a,ha,highRow⟩ := full
  have small : (hidden F L).card ≤ 1 := by
    have row := S.matching ha
    have sub : hidden F L ∪ support (pairsAt F L a) ⊆ outside L := by
      intro y h
      rcases mem_union.mp h with k|k
      · exact (mem_filter.mp k).1
      obtain ⟨e,m,q⟩ := mem_biUnion.mp k
      exact row.inside e m q
    have le := card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h => hidden_off h),
      row.card,S.pairCount,S.nine] at le
    omega
  obtain ⟨T⟩ := S.order
  obtain ⟨p,u,h⟩ := (nineBank S.nine).reduce S.nine T.R (T.edge S)
    (T.apart S (by decide)) (T.apart S (by decide))
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := h.rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨s⟩ := T.spare S H h
  have total := s.sum4 S.four (fun n => n)
  rw [← rows,total] at many
  obtain ⟨R,q,enough⟩ := s.load many
  have protect (e : Line) (sub : e ⊆ hidden F L) (two : e.card = 2) : middle p e ≠ u := by
    have := card_le_card sub
    omega
  obtain ⟨V,alt,offer⟩ := S.dispatch h.lab protect H
  obtain ⟨B,r,quotaB,cut⟩ := q.repair small enough alt offer
  refine r.complete S.g S.hl (fun _ m _ n ne touch => S.combine h.lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight r dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm

theorem Quad.fifteen (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 15 ≤ count F 3) : Colorable F := by
  have off : (↑(outer F L) : Set Line).PairwiseDisjoint id :=
    fun M m N n => dis M m N n
  have sub : (outer F L).biUnion id ⊆ outside L := by
    intro x h
    obtain ⟨M,m,k⟩ := mem_biUnion.mp h
    exact exteriorSub m k
  have bound := card_le_card sub
  rw [card_biUnion off,S.nine] at bound
  have total : (∑ M ∈ outer F L, (id M).card) = ∑ _M ∈ outer F L, 3 :=
    sum_congr rfl fun _ m => (mem_filter.mp m).2
  rw [total,sum_const,smul_eq_mul] at bound
  rw [S.tally] at many
  exact S.dozen dis (by omega)

theorem fifteen {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 15 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  exact of_completion (S.fifteen (separateCompletion dis) (many.trans more))

end EFL13M33Three.QuadNine
