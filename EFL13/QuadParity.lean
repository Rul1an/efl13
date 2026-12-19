module
public import EFL13.EvenLines
@[expose] public section

namespace EFL13Geometry
open Finset

/-- Points belonging to exactly one quad must lie on a pair. -/
theorem quad_pair_bound {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) :
    count Q 4 * (5 - count Q 4) ≤ 2 * count Q 2 := by
  classical
  let quads := Q.filter (·.card = 4)
  let pairs := Q.filter (·.card = 2)
  let covered (A : Line) := (quads.erase A).biUnion (fun L => L ∩ A)
  let single (A : Line) := A \ covered A
  have within (A : Line) : covered A ⊆ A := by
    intro x h
    obtain ⟨L,_,h⟩ := mem_biUnion.mp h
    exact (mem_inter.mp h).2
  have lb (A) (ha : A ∈ quads) : 5 - quads.card ≤ (single A).card := by
    obtain ⟨mem,sz⟩ := mem_filter.mp ha
    have per (L) (hl : L ∈ quads.erase A) : (L ∩ A).card ≤ 1 :=
      g.linear L (mem_filter.mp (mem_erase.mp hl).2).1 A mem (mem_erase.mp hl).1
    have bound := card_biUnion_le.trans (sum_le_sum per)
    change (covered A).card ≤ ∑ _L ∈ quads.erase A, 1 at bound
    rw [sum_const,card_erase_of_mem ha,nsmul_eq_mul,Nat.cast_id,mul_one] at bound
    have pos : 0 < quads.card := card_pos.mpr ⟨A,ha⟩
    change 5 - quads.card ≤ (A \ covered A).card
    rw [card_sdiff_of_subset (within A)]
    omega
  have disj : (↑quads : Set Line).PairwiseDisjoint single := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro x xa xb
    obtain ⟨xA,other⟩ := mem_sdiff.mp xa
    exact other (mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨Ne.symm ne,hb⟩,
      mem_inter.mpr ⟨(mem_sdiff.mp xb).1,xA⟩⟩)
  have incl : quads.biUnion single ⊆ pairs.biUnion id := by
    intro x hx
    obtain ⟨A,ha,hs⟩ := mem_biUnion.mp hx
    obtain ⟨mem,sz⟩ := mem_filter.mp ha
    obtain ⟨xA,no⟩ := mem_sdiff.mp hs
    obtain ⟨L,hl,xL⟩ := second_even_line g cap mem (Or.inr sz) x xA
    obtain ⟨ne,even⟩ := mem_erase.mp hl
    obtain ⟨memL,pair|quad⟩ := mem_filter.mp even
    · exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨memL,pair⟩,xL⟩
    · exact False.elim (no (mem_biUnion.mpr ⟨L,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨memL,quad⟩⟩,
        mem_inter.mpr ⟨xL,xA⟩⟩))
  have a := sum_le_sum lb
  have b := (card_le_card incl).trans card_biUnion_le
  rw [card_biUnion disj] at b
  have c (L) (hl : L ∈ pairs) : (id L).card = 2 := (mem_filter.mp hl).2
  rw [sum_congr rfl c,sum_const,nsmul_eq_mul,Nat.cast_id] at b
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at a
  change quads.card * (5 - quads.card) ≤ 2 * pairs.card
  simpa only [Nat.mul_comm pairs.card 2] using a.trans b

end EFL13Geometry
