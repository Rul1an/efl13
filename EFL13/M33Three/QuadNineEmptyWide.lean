module
public import EFL13.M33Three.QuadNineCrossEnd
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
variable {F : Finset Line} {L : Line}

/-- Two nonempty rows can be assigned distinct colours, allowing the use
    of a third row when both initial choices have the same colour. -/
theorem wideChoice (L : Line) (I : Point → Finset Shade)
    (big : 3 ≤ (L.biUnion I).card)
    (two : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ (I a).Nonempty ∧ (I b).Nonempty) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ ∃ i ∈ I a, ∃ j ∈ I b, i ≠ j := by
  obtain ⟨a,ha,b,hb,ab,⟨i,hi⟩,⟨j,hj⟩⟩ := two
  by_cases diff : i ≠ j
  · exact ⟨a,ha,b,hb,ab,i,hi,j,hj,diff⟩
  have another : ∃ k ∈ L.biUnion I, k ≠ i := by
    by_contra! h
    have sub : L.biUnion I ⊆ {i} := fun k hk => mem_singleton.mpr (h k hk)
    have lim := card_le_card sub
    rw [card_singleton] at lim
    omega
  obtain ⟨k,hk,ki⟩ := another
  obtain ⟨c,hc,m⟩ := mem_biUnion.mp hk
  by_cases ca : c = a
  · exact ⟨c,hc,b,hb,ca.symm ▸ ab,k,m,j,hj,fun kj => ki (kj.trans (not_not.mp diff).symm)⟩
  · exact ⟨c,hc,a,ha,ca,k,m,i,hi,ki⟩

theorem Quad.nonfullPair (S : Quad F L) (few : (saturated F L).card ≤ 2) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ r F L a ≤ 3 ∧ r F L b ≤ 3 := by
  have many : 1 < (L \ saturated F L).card := by
    have sub : saturated F L ⊆ L := filter_subset _ _
    rw [card_sdiff_of_subset sub,S.four]
    omega
  have small (a) (ha : a ∈ L \ saturated F L) : r F L a ≤ 3 := by
    obtain ⟨m,n⟩ := mem_sdiff.mp ha
    have cap := (S.row a m).1
    have ne : r F L a ≠ 4 := fun h => n (mem_filter.mpr ⟨m,h⟩)
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
  exact ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,ab,small a ha,small b hb⟩

end EFL13M33Three.QuadNine
