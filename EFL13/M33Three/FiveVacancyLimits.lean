module
public import EFL13.M33Three.FiveVacancyPatch
public import EFL13.M33Three.FiveVacancyCounts

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L : Line}

theorem Scene.load (S : Scene F L) (x : Point) (hx : x ∈ ext L) :
    deg (Anc F L) x + (emptyA F L).card ≤ 5 := by
  let A := L \ emptyA F L
  have le : deg (Anc F L) x ≤ A.card := by
    refine countVia (thru (Anc F L) x) A (fun M a => a ∈ M) ?_ ?_
    · intro M hm
      obtain ⟨anc,_⟩ := mem_thru.mp hm
      obtain ⟨a,h⟩ := card_pos.mp (show 0 < (M ∩ L).card by rw [(S.anc anc).2.1];decide)
      obtain ⟨ma,la⟩ := mem_inter.mp h
      refine ⟨a,mem_sdiff.mpr ⟨la,?_⟩,ma⟩
      intro e
      have pos : 0 < r F L a := card_pos.mpr ⟨M,mem_thru.mpr ⟨anc,ma⟩⟩
      exact pos.ne' (mem_filter.mp e).2
    · intro M hm N hn a ha ma na
      obtain ⟨m,xm⟩ := mem_thru.mp hm
      obtain ⟨n,xn⟩ := mem_thru.mp hn
      have ne : a ≠ x := fun h => (mem_sdiff.mp hx).2 (h ▸ (mem_sdiff.mp ha).1)
      exact S.g.eq (mem_filter.mp m).1 (mem_filter.mp n).1 ne ma xm na xn
  have sub : emptyA F L ⊆ L := filter_subset _ _
  have eq : A.card + (emptyA F L).card = 5 :=
    (card_sdiff_add_card_eq_card sub).trans S.five
  omega

theorem Scene.localBound (S : Scene F L) (x : Point) (hx : x ∈ ext L) :
    deg (Anc F L) x + 2 * deg (outer F L) x ≤ 7 := by
  have sub : thru (Anc F L) x ∪ thru (outer F L) x ⊆ thru (core F L) x := by
    intro M h
    rcases mem_union.mp h with l|r
    · exact mem_thru.mpr ⟨mem_union_left _ (mem_thru.mp l).1,(mem_thru.mp l).2⟩
    exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp (mem_thru.mp r).1).1,(mem_thru.mp r).2⟩
  have dis : Disjoint (thru (Anc F L) x) (thru (outer F L) x) :=
    disjoint_left.mpr fun _ m n => disjoint_left.mp anc_disjoint_out
      (mem_thru.mp m).1 (mem_filter.mp (mem_thru.mp n).1).1
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  have bound := S.degree x hx
  unfold deg at *
  omega

theorem Scene.budget (S : Scene F L) :
    (Anc F L).card + 4*(emptyA F L).card + 3*(singleA F L).card ≤ 20 := by
  have small : (∑ a ∈ L, (r F L a + (if r F L a = 0 then 4 else 0) +
      (if r F L a = 1 then 3 else 0))) ≤ ∑ _a ∈ L, 4 := by
    apply sum_le_sum
    intro a ha
    have le := left_budget S.g ha
    have eight : (univ \ L).card = 8 := S.eight
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,S.dsum.2.2,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,S.five] at small
  unfold emptyA singleA
  omega

theorem Scene.limits (S : Scene F L) :
    (outer F L).card ≤ 7 ∧ (emptyA F L).card ≤ 2 ∧
    4*(emptyA F L).card+3*(singleA F L).card ≤ 6+(outer F L).card :=
  capacity (ext L) S.eight _ _ _ _ _ _ S.total S.dsum.1 S.dsum.2.1 S.budget S.localBound S.load

end EFL13M33Three.Vacancy
