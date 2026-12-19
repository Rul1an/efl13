module
public import EFL13.M33Three.FlatCutSpare
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
def Level (Q : Family) := hist Q = (0,1,2,6,4)
def minor (Q : Family) := univ.filter (fun p => degree Q p ≤ 2)

theorem sizes (d : Data Q) (f : Level Q) :
    (low Q 1).card = 1 ∧ (low Q 2).card = 2 ∧ (normal Q).card = 6 ∧ (high Q).card = 4 := by
  rw [number d.top]
  simp only [Level,hist,Prod.mk.injEq] at f
  exact f.2

theorem minor_eq (d : Data Q) : minor Q = low Q 1 ∪ low Q 2 := by
  ext p
  have := d.pos p
  simp only [minor,low,mem_union,mem_filter,mem_univ,true_and]
  omega

def price (Q : Family) (T : Line) := 1 + (minor Q ∩ T).card - (high Q ∩ T).card

theorem disjoint_load (d : Data Q) (ht : T ∈ tri Q) :
    (minor Q ∩ T).card + (high Q ∩ T).card ≤ 3 ∧
    (high Q ∩ T).card ≤ 1 + (minor Q ∩ T).card := by
  have ds : Disjoint (minor Q ∩ T) (high Q ∩ T) := by
    refine disjoint_left.mpr fun p l h => ?_
    have := (mem_filter.mp (mem_inter.mp l).1).2
    have := (mem_filter.mp (mem_inter.mp h).1).2
    omega
  have le := card_le_card (union_subset (inter_subset_right (s₁:=minor Q) (s₂:=T))
    (inter_subset_right (s₁:=high Q) (s₂:=T)))
  rw [card_union_of_disjoint ds,(mem_filter.mp ht).2] at le
  refine ⟨le,?_⟩
  by_cases z : (minor Q ∩ T).card = 0
  · have step (p) (pt : p ∈ T) : 3 + (if p ∈ high Q then 1 else 0) ≤ degree Q p := by
      have ne : ¬degree Q p ≤ 2 := by
        intro e
        have m : p ∈ minor Q ∩ T := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,pt⟩
        rw [card_eq_zero.mp z] at m
        exact notMem_empty _ m
      simp only [high,mem_filter,mem_univ,true_and]
      split <;> omega
    have bound := (sum_le_sum step).trans (d.flat T ht)
    rw [sum_add_distrib,sum_const,smul_eq_mul,(mem_filter.mp ht).2,← card_filter,
      filter_mem_eq_inter,inter_comm] at bound
    omega
  omega

theorem total_price (d : Data Q) (f : Level Q) : ∑ T ∈ tri Q, price Q T = 2 := by
  obtain ⟨one,two,_,h⟩ := sizes d f
  have hi (p) (hp : p ∈ high Q) : degree Q p = 4 := le_antisymm (d.top p) (mem_filter.mp hp).2
  have lo (i) (p) (hp : p ∈ low Q i) : degree Q p = i := (mem_filter.mp hp).2
  have ds : Disjoint (low Q 1) (low Q 2) := by
    refine disjoint_left.mpr fun p a b => ?_
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  have eq (T) (ht : T ∈ tri Q) : price Q T + (high Q ∩ T).card = 1 + (minor Q ∩ T).card :=
    Nat.sub_add_cancel (disjoint_load d ht).2
  have both := sum_congr rfl eq
  have n : (tri Q).card = 13 := d.count13
  rw [sum_add_distrib,sum_add_distrib,← incidence,← incidence,sum_congr rfl hi,
    minor_eq d,sum_union ds,sum_congr rfl (lo 1),sum_congr rfl (lo 2),
    sum_const,sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,one,two,h,n] at both
  omega

theorem joint (d : Data Q) (ht : T ∈ tri Q) (hx : x ∈ minor Q)
    (hy : y ∈ minor Q) (xy : x ≠ y) (xt : x ∈ T) (yt : y ∈ T) : 2 ≤ price Q T := by
  have ge := card_le_card (insert_subset (mem_inter.mpr ⟨hx,xt⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,yt⟩)))
  rw [card_pair xy] at ge
  have := (disjoint_load d ht).1
  unfold price
  omega
end EFL13M33Three.Outside.Regular.Leaf
