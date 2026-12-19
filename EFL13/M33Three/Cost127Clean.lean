module
public import EFL13.M33Three.Cost127Counts
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem partition (d : Data Q) (ht : T ∈ tri Q) :
    (low Q 2 ∩ T).card + (normal Q ∩ T).card + (low Q 4 ∩ T).card = 3 := by
  have h := d.histogram
  simp only [hist,Prod.mk.injEq] at h
  have pt (p) (hp : p ∈ T) :
      (if degree Q p = 2 then 1 else 0) + (if degree Q p = 3 then 1 else 0) +
      (if degree Q p = 4 then 1 else 0) = 1 := by
    have notOne : degree Q p ≠ 1 := by
      intro one
      have := card_pos.mpr (show (low Q 1).Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,one⟩⟩)
      omega
    have := d.top p
    have : 0 < degree Q p := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hp⟩⟩
    split_ifs <;> omega
  have tally (v) : (low Q v ∩ T).card = ∑ x ∈ T, if degree Q x = v then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext; simp [low]; tauto
  change _ + (low Q 3 ∩ T).card + _ = 3
  rw [tally,tally,tally,← sum_add_distrib,← sum_add_distrib,sum_congr rfl pt,sum_const,
    smul_eq_mul,(mem_filter.mp ht).2]

theorem lone (d : Data Q) (m : T ∈ mixed Q) : (low Q 2 ∩ T).card = 1 := by
  obtain ⟨tt,n⟩ := mem_filter.mp m
  have := partition d tt
  rcases classify d tt with h|h|h <;> omega

def Pure (Q : Family) (x : Fin 13) :=
  x ∈ low Q 2 ∧ ∀ T ∈ tri Q, x ∈ T → (low Q 4 ∩ T).card = 2

theorem untouched (d : Data Q) : ∃ x y, x ≠ y ∧ Pure Q x ∧ Pure Q y := by
  let W := (mixed Q).biUnion fun T => low Q 2 ∩ T
  have le : W.card ≤ 3 := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun T h => lone d (T:=T) h),sum_const,smul_eq_mul,(counts d).2]
  have sub : W ⊆ low Q 2 := by
    intro x hx
    obtain ⟨T,_,m⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp m).1
  have purePt (z) (hz : z ∈ low Q 2 \ W) : Pure Q z := by
    obtain ⟨lz,out⟩ := mem_sdiff.mp hz
    refine ⟨lz,?_⟩
    intro T ht zt
    have := partition d ht
    have : 0 < (low Q 2 ∩ T).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨lz,zt⟩⟩
    rcases classify d ht with e|e|e
    · omega
    · exact (out (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨ht,e.1⟩,mem_inter.mpr ⟨lz,zt⟩⟩)).elim
    exact e.2
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (low Q 2 \ W).card by
    rw [card_sdiff_of_subset sub,d.sizes.1]; omega)
  exact ⟨x,y,ne,purePt _ hx,purePt _ hy⟩
end EFL13M33Three.Outside.Regular.Cost127
