module
public import EFL13.M33Three.Cost127Clean
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem meets (d : Data Q) (hx : x ∈ normal Q) : ∃ T ∈ mixed Q, x ∈ T := by
  obtain ⟨B,hb,eq⟩ := mem_image.mp (show (normal Q).erase x ∈ (ordinary Q).image (fun T => normal Q ∩ T) by
    rw [full d]
    exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hx,d.sizes.2.1]⟩)
  have miss : x ∉ B := by
    intro m
    have := mem_inter.mpr ⟨hx,m⟩
    rw [eq] at this
    exact notMem_erase _ _ this
  by_contra! no
  have sub : atPt (tri Q) x ⊆ (ordinary Q).erase B := by
    intro T ht
    obtain ⟨tt,xt⟩ := mem_filter.mp ht
    have : 0 < (normal Q ∩ T).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,xt⟩⟩
    refine mem_erase.mpr ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨tt,?_⟩⟩
    rcases classify d tt with h|h|h
    · exact h.1
    · exact (no T (mem_filter.mpr ⟨tt,h.1⟩) xt).elim
    omega
  have le := card_le_card sub
  rw [card_erase_of_mem hb,(counts d).1] at le
  have : (atPt (tri Q) x).card = 3 := (mem_filter.mp hx).2
  omega

theorem distinct_low (d : Data Q) :
    ∃ U ∈ mixed Q, ∃ V ∈ mixed Q, ∃ x ∈ low Q 2, ∃ y ∈ low Q 2, x ∈ U ∧ y ∈ V ∧ x ≠ y := by
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (mixed Q).card by rw [(counts d).2]; decide)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low Q 2 ∩ U).card by rw [lone d hu]; decide)
  obtain ⟨lx,xu⟩ := mem_inter.mp hx
  obtain ⟨V,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (atPt (tri Q) x).card < (mixed Q).card by
      rw [(counts d).2,show (atPt (tri Q) x).card = 2 from (mem_filter.mp lx).2]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (low Q 2 ∩ V).card by rw [lone d hv]; decide)
  obtain ⟨ly,yv⟩ := mem_inter.mp hy
  exact ⟨U,hu,V,hv,x,lx,y,ly,xu,yv,fun eq => out (mem_filter.mpr ⟨(mem_filter.mp hv).1,eq.symm ▸ yv⟩)⟩
end EFL13M33Three.Outside.Regular.Cost127
