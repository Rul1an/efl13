module
public import EFL13.AnchorColour
@[expose] public section

namespace EFLReservePeel
open Finset EFLCritical

/-- All members of a colour-critical subfamily have at least k neighbours
already in the ambient family. -/
theorem colour_of_few_high {n k : Nat} {H S : Family n}
    (few : S.card ≤ k)
    (hard : ∀ L ∈ H, k ≤ (neighbors H L).card → L ∈ S) : Colorable H k := by
  by_contra bad
  obtain ⟨B,sub,badB,_,deg⟩ := critical_core H bad
  have inside : B ⊆ S := by
    intro L hl
    have incl : neighbors B L ⊆ neighbors H L := by
      intro A ha
      obtain ⟨m,hit⟩ := mem_filter.mp ha
      obtain ⟨ne,hA⟩ := mem_erase.mp m
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hA⟩,hit⟩
    exact hard L (sub hl) ((deg L hl).trans (card_le_card incl))
  exact (not_lt_of_ge ((card_le_card inside).trans few)) (lt_card_of_bad B badB)

/-- Reserve one colour for a disjoint family. All remaining lines except
the small set S must see fewer than k remaining neighbours. -/
theorem reserve_colour {n k : Nat} {Q R S : Family n}
    (apart : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (few : S.card ≤ k)
    (hard : ∀ L ∈ Q \ R, k ≤ (neighbors (Q \ R) L).card → L ∈ S) :
    Colorable Q (k+1) := by
  obtain ⟨col,bound,proper⟩ := colour_of_few_high few hard
  let c (L : Line n) := if L ∈ R then k else col L
  refine ⟨c, ?_, ?_⟩
  · intro L hl
    by_cases h : L ∈ R
    · simp [c,h]
    · have b := bound L (mem_sdiff.mpr ⟨hl,h⟩)
      simp [c,h]; omega
  · intro L hl M hm ne meet
    by_cases a : L ∈ R <;> by_cases b : M ∈ R
    · obtain ⟨x,hx⟩ := meet
      obtain ⟨xl,xm⟩ := mem_inter.mp hx
      exact False.elim (disjoint_left.mp (apart L a M b ne) xl xm)
    · have low := bound M (mem_sdiff.mpr ⟨hm,b⟩)
      simp [c,a,b]; omega
    · have low := bound L (mem_sdiff.mpr ⟨hl,a⟩)
      simp [c,a,b]; omega
    · simpa [c,a,b] using proper L (mem_sdiff.mpr ⟨hl,a⟩) M (mem_sdiff.mpr ⟨hm,b⟩) ne meet

end EFLReservePeel
