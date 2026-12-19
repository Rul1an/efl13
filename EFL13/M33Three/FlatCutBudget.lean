module
public import EFL13.M33Three.FlatCutClose
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
def fee (Q : Family) (T : Line) := 1 + (low Q 2 ∩ T).card - (high Q ∩ T).card

theorem disjoint_load (d : Data Q) (f : FourLow Q) (ht : T ∈ tri Q) :
    (low Q 2 ∩ T).card + (high Q ∩ T).card ≤ 3 ∧
    (high Q ∩ T).card ≤ 1 + (low Q 2 ∩ T).card := by
  have ds : Disjoint (low Q 2 ∩ T) (high Q ∩ T) := by
    refine disjoint_left.mpr fun p l h => ?_
    have := (mem_filter.mp (mem_inter.mp l).1).2
    have := (mem_filter.mp (mem_inter.mp h).1).2
    omega
  have le := card_le_card (union_subset (inter_subset_right (s₁:=low Q 2) (s₂:=T))
    (inter_subset_right (s₁:=high Q) (s₂:=T)))
  rw [card_union_of_disjoint ds,(mem_filter.mp ht).2] at le
  refine ⟨le,?_⟩
  by_cases z : (low Q 2 ∩ T).card = 0
  · have step (p) (pt : p ∈ T) : 3 + (if p ∈ high Q then 1 else 0) ≤ degree Q p := by
      have := (low_four d f).2.2 p
      have ne : degree Q p ≠ 2 := by
        intro e
        have m : p ∈ low Q 2 ∩ T := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,pt⟩
        rw [card_eq_zero.mp z] at m
        exact notMem_empty _ m
      simp only [high,mem_filter,mem_univ,true_and]
      split <;> omega
    have bound := (sum_le_sum step).trans (d.flat T ht)
    rw [sum_add_distrib,sum_const,smul_eq_mul,(mem_filter.mp ht).2,← card_filter,
      filter_mem_eq_inter,inter_comm] at bound
    omega
  omega

theorem total_fee (d : Data Q) (f : FourLow Q) : ∑ T ∈ tri Q, fee Q T = 5 := by
  obtain ⟨l,h,_⟩ := low_four d f
  have hi (p) (hp : p ∈ high Q) : degree Q p = 4 := le_antisymm (d.top p) (mem_filter.mp hp).2
  have lo (p) (hp : p ∈ low Q 2) : degree Q p = 2 := (mem_filter.mp hp).2
  have eq (T) (ht : T ∈ tri Q) : fee Q T + (high Q ∩ T).card = 1 + (low Q 2 ∩ T).card :=
    Nat.sub_add_cancel (disjoint_load d f ht).2
  have both := sum_congr rfl eq
  have n : (tri Q).card = 13 := d.count13
  rw [sum_add_distrib,sum_add_distrib,← incidence,← incidence,sum_congr rfl hi,
    sum_congr rfl lo,sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,l,h,n] at both
  omega

theorem joint (d : Data Q) (f : FourLow Q) (ht : T ∈ tri Q) (hx : x ∈ low Q 2)
    (hy : y ∈ low Q 2) (xy : x ≠ y) (xt : x ∈ T) (yt : y ∈ T) : 2 ≤ fee Q T := by
  have ge := card_le_card (insert_subset (mem_inter.mpr ⟨hx,xt⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,yt⟩)))
  rw [card_pair xy] at ge
  have := (disjoint_load d f ht).1
  unfold fee
  omega
end EFL13M33Three.Outside.Regular.FlatCut
