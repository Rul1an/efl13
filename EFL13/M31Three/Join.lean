module
public import EFL13.M30Mixed.Result
@[expose] public section
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def Three31Complete := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 4) →
  count Q 2 = 12 → count Q 4 = 3 → count Q 3 ≤ 18 → Colorable Q
theorem through31_of (done : Three31Complete) (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cov : Covers Q) (hi : Q.card ≤ 31) : Colorable Q := by
  by_cases small : Q.card ≤ 30
  · exact exact_at_most_thirty Q sz lin cov small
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
  have cases31 : (p=9 ∧ t=21 ∧ q=1 ∧ f=0) ∨ (p=12 ∧ t=16 ∧ q=3 ∧ f=0) ∨
      (p=11 ∧ t=19 ∧ q=0 ∧ f=1) ∨ (q=2 ∧ f=1) ∨ (q=4 ∧ f=1) ∨
      (q=1 ∧ f=2) ∨ (q=0 ∧ f=3) := by
    have qm : q ≤ 4 := by omega
    interval_cases f <;> interval_cases q <;> omega
  rcases cases31 with ⟨hp,ht,hq,hf⟩ | ⟨hp,ht,hq,hf⟩ | ⟨hp,ht,hq,hf⟩ |
    ⟨hq,hf⟩ | ⟨hq,hf⟩ | ⟨hq,hf⟩ | ⟨hq,hf⟩
  · exact EFLM31One.one_quad_nine_pairs Q ⟨sz,lin,cov⟩ (short hf) hq hp (by change t ≤ 22; omega)
  · exact done Q ⟨sz,lin,cov⟩ (short hf) hp hq (by change t ≤ 18;omega)
  · exact EFLM31Five.eleven_pairs_five Q ⟨sz,lin,cov⟩ cap hp (by change t ≤ 22; omega) hq hf
  · exact EFLMixedLong.oneFive2 sz lin cap hf hq
  · exact EFLMixedLong.oneFive4 sz lin cap hf hq
  · exact EFLTwoFivesOneQuadAll.two_fives_one_quad Q sz lin cap hf hq
  · exact EFLThreeFivesZeroQuad.three_fives_no_quad Q sz lin cap hf hq
end EFLNextDec10
