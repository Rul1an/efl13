module
public import EFL13.M29Three.Through29
public import EFL13.M30Two.Full
public import EFL13.SixPairSupport
@[expose] public section
namespace EFLM30Mixed
open Finset EFLNextDec10 EFL13Geometry EFL13Completion
def MixedComplete := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 5) →
  count Q 4 = 1 → count Q 5 = 1 → count Q 2 = 11 → count Q 3 ≤ 18 → Colorable Q

theorem through_thirty_of (mixed : MixedComplete) (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cov : Covers Q) (hi : Q.card ≤ 30) : Colorable Q := by
  by_cases small : Q.card ≤ 29
  · exact exact_at_most_twenty_nine Q sz lin cov small
  by_cases large : ∃ L ∈ Q, 6 ≤ L.card
  · exact longLine13 Q (by omega) sz lin cov large
  have cap (L : Line) (hl : L ∈ Q) : L.card ≤ 5 := by by_contra! h; exact large ⟨L,hl,h⟩
  by_cases many : 5 ≤ count Q 4
  · exact EFLFiveAnchors.five_quads_colorable sz lin many
  by_cases sk : (count Q 5 = 2 ∧ 3 ≤ count Q 4) ∨ (count Q 5 = 3 ∧ 1 ≤ count Q 4)
  · exact EFLSK.skeleton_types_colour Q sz lin cap sk
  have fmax := EFLF3.three_fives_max Q lin
  obtain ⟨lines,pairs⟩ := rank_five_counts sz lin cov cap
  let p := count Q 2
  let t := count Q 3
  let q := count Q 4
  let f := count Q 5
  change p+t+q+f = Q.card at lines
  change p+3*t+6*q+10*f=78 at pairs
  change ¬ 5 ≤ q at many
  change f ≤ 3 at fmax
  change ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q) at sk
  have short (hf : f=0) (L) (hl : L∈Q) : L.card ≤ 4 := by
    have le := cap L hl
    by_contra! h
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,by omega⟩⟩
    change 0<f at pos
    omega
  have cases30 : (p=6 ∧ q=0 ∧ f=0) ∨ (p=9 ∧ t=19 ∧ q=2 ∧ f=0) ∨ (q=4 ∧ f=0) ∨
      (p=11 ∧ t=17 ∧ q=1 ∧ f=1) ∨ (q=3 ∧ f=1) ∨ (q=0 ∧ f=2) ∨ (q=2 ∧ f=2) := by
    have qm : q ≤ 4 := by omega
    interval_cases f <;> interval_cases q <;> omega
  rcases cases30 with ⟨hp,hq,hf⟩ | ⟨hp,ht,hq,hf⟩ | ⟨hq,hf⟩ |
    ⟨hp,ht,hq,hf⟩ | ⟨hq,hf⟩ | ⟨hq,hf⟩ | ⟨hq,hf⟩
  · apply EFLOddLines.six_pairs_rank_three Q ⟨sz,lin,cov⟩ _ hp.le
    intro L l
    have h := short hf L l
    by_contra! h'
    have pos : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    change 0 < q at pos
    omega
  · exact EFLM30Two.Full.profile30 Q ⟨sz,lin,cov⟩ (short hf) hq hp (by change t ≤ 20; omega)
  · exact EFLMixedLong.fourQuadsOnly sz lin cap hf hq
  · exact mixed Q ⟨sz,lin,cov⟩ cap hq hf hp (by change t ≤ 18; omega)
  · exact EFLMixedLong.oneFive3 sz lin cap hf hq
  · exact EFLF2Q0.f2q0_colorable sz lin cap hf hq
  · exact EFLTwoFivesTwoQuads.two_fives_two_quads Q sz lin cap hf hq
end EFLM30Mixed
