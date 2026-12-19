module
public import EFL13.M33Three.CoreVolume
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family}

def border (Q S : Family) : Line := (used S).filter fun p => degree S p < degree Q p

theorem border_le_two (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (sub : S ⊆ tri Q) (eq : (used S).card = S.card) : (border Q S).card ≤ 2 := by
  have within : ∑ p ∈ used S, degree S p = 3*S.card := by
    rw [← volume sub]
    apply sum_subset (subset_univ _)
    intro p _ h
    simp [used] at h
    exact h
  have top := sum_le_sum_of_subset_of_nonneg (f:=fun p => degree Q p - 3)
    (subset_univ (used S)) (fun _ _ _ => Nat.zero_le _)
  have excess := top.trans (total_excess lin t hi)
  have le := sum_le_sum (s:=used S) (fun p _ => show
    degree S p + (if degree S p < degree Q p then 1 else 0) ≤ 3 + (degree Q p - 3) from by
      have := deg_mono sub p
      split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,within,sum_const,smul_eq_mul,← card_filter,eq] at le
  unfold border
  omega

theorem external_point (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (sub : S ⊆ tri Q) (eq : (used S).card = S.card) (p) (hp : p ∈ (used S)ᶜ) :
    2 * degree Q p + 1 ≤ (used S)ᶜ.card + 2 := by
  have le : support Q p ⊆ (used S)ᶜ ∪ border Q S := by
    intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    obtain ⟨tq,pt⟩ := mem_filter.mp ht
    by_cases active : x ∈ used S
    · refine mem_union_right _ (mem_filter.mpr ⟨active,?_⟩)
      unfold degree
      apply card_lt_card
      refine ⟨filter_subset_filter _ ((tri_sub sub).symm ▸ sub),fun inv => ?_⟩
      have st := (mem_filter.mp (inv (mem_filter.mpr ⟨tq,xt⟩))).1
      exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨T,mem_filter.mpr ⟨st,pt⟩⟩⟩)
    exact mem_union_left _ (mem_compl.mpr active)
  have bound := (card_le_card le).trans (card_union_le _ _)
  rw [support_size lin p (by have := (tight_range lin t hi p).1; omega)] at bound
  exact bound.trans (Nat.add_le_add_left (border_le_two lin t hi sub eq) _)

theorem critical_full (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (needs : Needs52 Q) : Critical (tri Q) := by
  obtain ⟨S,sub,lo,top,crit⟩ := critical_nine lin t hi needs
  by_cases eq : S.card = 13
  · have same := eq_of_subset_of_card_le sub (show (tri Q).card ≤ S.card by
      change (tri Q).card = 13 at t
      omega)
    exact same ▸ crit
  have size := used_size lin t hi sub crit lo (by omega)
  let B := (used S)ᶜ
  have nb : B.card = 13 - S.card := by rw [show B = (used S)ᶜ from rfl,card_compl,size,Fintype.card_fin]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < B.card by omega)
  have ob (x) (hx : x ∈ B) : 2 * degree Q x + 1 ≤ B.card + 2 :=
    external_point lin t hi sub size x hx
  have big := ob p hp
  have := (tight_range lin t hi p).1
  obtain ⟨x,y,h,k,_,_,_,low,_⟩ := energy121 lin t needs.1.1 hi
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Line).card < B.card by
      have le := card_insert_le x ({y} : Line)
      rw [card_singleton] at le
      omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have := low z out.1 out.2
  have := ob z hz
  omega
end EFL13M33Three.Outside.Regular
