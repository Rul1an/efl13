module
public import EFL13.M33Three.Cost127Mixed
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {i j v : Fin 13}

theorem mixed_edge (d : Data Q) (m : T ∈ mixed Q) :
    ∃ i ∈ normal Q, ∃ h ∈ low Q 4, ∃ v ∈ low Q 2, T = {i,h,v} := by
  obtain ⟨tt,n⟩ := mem_filter.mp m
  have high : (low Q 4 ∩ T).card = 1 := by rcases classify d tt with a|a|a <;> omega
  obtain ⟨i,ii⟩ := card_eq_one.mp n
  obtain ⟨h,hh⟩ := card_eq_one.mp high
  obtain ⟨v,vv⟩ := card_eq_one.mp (lone d m)
  obtain ⟨ni,it⟩ := mem_inter.mp (show i ∈ normal Q ∩ T by simp [ii])
  obtain ⟨nh,ht⟩ := mem_inter.mp (show h ∈ low Q 4 ∩ T by simp [hh])
  obtain ⟨nv,vt⟩ := mem_inter.mp (show v ∈ low Q 2 ∩ T by simp [vv])
  have := (mem_filter.mp ni).2
  have := (mem_filter.mp nh).2
  have := (mem_filter.mp nv).2
  refine ⟨i,ni,h,nh,v,nv,(eq_of_subset_of_card_le
    (insert_subset it (insert_subset ht (singleton_subset_iff.mpr vt))) ?_).symm⟩
  rw [(mem_filter.mp tt).2,card_insert_of_notMem (by simp; grind),card_pair (by grind)]

theorem regular_edge (d : Data Q) (ni : i ∈ normal Q) (nj : j ∈ normal Q) (ne : i ≠ j) :
    ∃ h ∈ low Q 4, ({i,j,h} : Line) ∈ ordinary Q := by
  obtain ⟨T,ht,eq⟩ := mem_image.mp (show ({i,j} : Line) ∈ (ordinary Q).image (fun T => normal Q ∩ T) by
    rw [full d]; exact mem_powersetCard.mpr ⟨insert_subset ni (singleton_subset_iff.mpr nj),card_pair ne⟩)
  obtain ⟨tt,n⟩ := mem_filter.mp ht
  have high : (low Q 4 ∩ T).card = 1 := by rcases classify d tt with a|a|a <;> omega
  obtain ⟨h,hh⟩ := card_eq_one.mp high
  obtain ⟨nh,th⟩ := mem_inter.mp (show h ∈ low Q 4 ∩ T by simp [hh])
  have sub : ({i,j} : Line) ⊆ T := by rw [← eq]; exact inter_subset_right
  have it := sub (mem_insert_self _ _)
  have jt := sub (by simp : j ∈ ({i,j} : Line))
  have := (mem_filter.mp ni).2
  have := (mem_filter.mp nj).2
  have := (mem_filter.mp nh).2
  have shape : ({i,j,h} : Line) = T := by
    apply eq_of_subset_of_card_le (insert_subset it (insert_subset jt (singleton_subset_iff.mpr th)))
    rw [(mem_filter.mp tt).2,card_insert_of_notMem (by simp; grind),card_pair (by grind)]
  exact ⟨h,nh,by rwa [shape]⟩

theorem single_normal (d : Data Q) (m : T ∈ mixed Q) (n : A ∈ mixed Q)
    (ni : i ∈ normal Q) (it : i ∈ T) (ia : i ∈ A) : T = A := by
  let G := (mixed Q).erase T
  by_contra ne
  have sub : (normal Q).erase i ⊆ ((G.erase A).biUnion fun U => normal Q ∩ U) := by
    intro x hx
    obtain ⟨xi,nx⟩ := mem_erase.mp hx
    obtain ⟨U,u,xu⟩ := meets d nx
    have iu : i ∉ U := fun h => xi (card_le_one.mp (mem_filter.mp u).2.le x
      (mem_inter.mpr ⟨nx,xu⟩) i (mem_inter.mpr ⟨ni,h⟩))
    exact mem_biUnion.mpr ⟨U,mem_erase.mpr ⟨fun e => iu (e.symm ▸ ia),
      mem_erase.mpr ⟨fun e => iu (e.symm ▸ it),u⟩⟩,mem_inter.mpr ⟨nx,xu⟩⟩
  have one (U) (hu : U ∈ G.erase A) : (normal Q ∩ U).card = 1 :=
    (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hu))).2
  have le := (card_le_card sub).trans card_biUnion_le
  have ag : A ∈ G := mem_erase.mpr ⟨Ne.symm ne,n⟩
  rw [card_erase_of_mem ni,d.sizes.2.1,sum_congr rfl one,sum_const,smul_eq_mul,card_erase_of_mem ag] at le
  unfold G at le
  rw [card_erase_of_mem m,(counts d).2] at le
  omega
end EFL13M33Three.Outside.Regular.Cost127
