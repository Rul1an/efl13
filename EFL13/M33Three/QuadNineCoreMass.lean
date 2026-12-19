module
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
set_option maxHeartbeats 4800000
variable {Q S : Family} {H : Line}

theorem enoughNeighbours {M : Line} (m : M ∈ S) (three : M.card = 3)
    (many : 6 < (nbrs S M).card) : 10 ≤ ∑ p ∈ M, (atPt S p).card := by
  let f := fun p => (atPt S p).erase M
  have within : nbrs S M ⊆ M.biUnion f := by
    intro T ht
    obtain ⟨st,ne,p,hp⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p,(mem_inter.mp hp).1,
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨st,(mem_inter.mp hp).2⟩⟩⟩
  have le : (nbrs S M).card ≤ ∑ p ∈ M, (f p).card :=
    (card_le_card within).trans card_biUnion_le
  have eq : ∑ p ∈ M, (atPt S p).card = ∑ p ∈ M, ((f p).card + 1) := by
    refine sum_congr rfl ?_
    intro p hp
    have mem : M ∈ atPt S p := mem_filter.mpr ⟨m,hp⟩
    have pos := card_pos.mpr ⟨M,mem⟩
    unfold f
    rw [card_erase_of_mem mem]
    omega
  rw [eq,sum_add_distrib,sum_const,smul_eq_mul,three]
  omega

theorem overfull (t : (tri Q).card = 14)
    (large : ∀ M ∈ tri Q, 10 ≤ ∑ p ∈ M, (atPt (tri Q) p).card)
    (high : ∀ p, p ∈ H ↔ 4 ≤ (atPt (tri Q) p).card)
    (size : H.card = 3) (top : ∀ p ∈ H, degree Q p = 4) : False := by
  have hit (M) (m : M ∈ tri Q) : 1 ≤ (H ∩ M).card := by
    by_contra! h
    have small (p) (hp : p ∈ M) : (atPt (tri Q) p).card ≤ 3 := by
      by_contra! z
      have pos : 0 < (H ∩ M).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨(high p).mpr z,hp⟩⟩
      omega
    have le := sum_le_sum small
    rw [sum_const,smul_eq_mul,(mem_filter.mp m).2] at le
    have := large M m
    omega
  have bound := sum_le_sum hit
  rw [← incidence,sum_const,smul_eq_mul,t] at bound
  have eq : (∑ p ∈ H, degree Q p) = ∑ _p ∈ H, 4 := sum_congr rfl top
  rw [eq,sum_const,smul_eq_mul,size] at bound
  omega

end EFL13M33Three.Outside.Regular.Core14
