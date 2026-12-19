module
public import EFL13.ShortNine.Result
@[expose] public section

namespace EFLShortQuadNine
open Finset EFL13Geometry

/-- At the short-range entry, nine quads force the m33 profile. -/
theorem short_nine_quads (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (lo : 33 ≤ Q.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (q9 : count Q 4 = 9) :
    EFL13Completion.Colorable Q := by
  have zero (k : ℕ) (large : 6 ≤ k) : count Q k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L h
    obtain ⟨hl,he⟩ := mem_filter.mp h
    have := cap L hl
    omega
  have tally := weighted Q size linear cover
  simp [EFL13Geometry.counts,EFL13Profiles.weight,EFL13Profiles.costs,zero,q9] at tally
  have t0 : count Q 3 = 0 := by omega
  have f0 : count Q 5 = 0 := by omega
  have cap4 (L : Line) (hl : L ∈ Q) : L.card ≤ 4 := by
    have upper := cap L hl
    by_contra!
    have c5 : L.card = 5 := by omega
    have pop : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,c5⟩⟩
    omega
  exact m33_p24_t0_q9_f0_colorable Q size linear cover cap4 t0 q9

end EFLShortQuadNine
