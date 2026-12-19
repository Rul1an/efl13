module
public import EFL13.TwoFivesOneQuadAll.Result
public import EFL13.ThreeFivesZeroQuad.Result
public import EFL13.MixedLongDec10.Result2
public import EFL13.MixedLongDec10.Result3
public import EFL13.MixedLongDec10.Result4
public import EFL13.MixedLongDec10.PureFour
public import EFL13.F2Q0.ColorComplete
public import EFL13.NextDec10.CoverOneFiveOneQuad
public import EFL13.PaschDec10.ExtractFamily
public import EFL13.PaschDec10.Choice
@[expose] public section

/-! Families covered by the additional colouring proofs used in the outer and short cases. -/
namespace EFL13Geometry
open EFL13Completion

def closedExtra (Q : Family) : Prop :=
  (∀ L ∈ Q, L.card ≤ 5) ∧ (
    count Q 5 = 2 ∧ count Q 4 = 1 ∨
    count Q 5 = 3 ∧ count Q 4 = 0 ∨
    count Q 5 = 1 ∧ (count Q 4 = 2 ∨ count Q 4 = 3 ∨ count Q 4 = 4) ∨
    count Q 5 = 2 ∧ count Q 4 = 0 ∨
    count Q 5 = 0 ∧ count Q 4 = 4 ∨
    Covers Q ∧ count Q 5 = 1 ∧ count Q 4 = 1 ∧ count Q 2 ≤ 8 ∧ count Q 3 ≤ 21 ∨
    EFLPasch.containsPasch Q)

theorem closedExtra_colorable {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    (h : closedExtra Q) : Colorable Q := by
  obtain ⟨cap, ⟨f,q⟩ | ⟨f,q⟩ | ⟨f,q | q | q⟩ | ⟨f,q⟩ | ⟨f,q⟩ | ⟨cov,f,q,p,t⟩ | pasch⟩ := h
  · exact EFLTwoFivesOneQuadAll.two_fives_one_quad Q size linear cap f q
  · exact EFLThreeFivesZeroQuad.three_fives_no_quad Q size linear cap f q
  · exact EFLMixedLong.oneFive2 size linear cap f q
  · exact EFLMixedLong.oneFive3 size linear cap f q
  · exact EFLMixedLong.oneFive4 size linear cap f q
  · exact EFLF2Q0.f2q0_colorable size linear cap f q
  · exact EFLMixedLong.fourQuadsOnly size linear cap f q
  · exact EFLNextDec10.oneFiveOneQuad_eightPairs Q ⟨size,linear,cov⟩ cap p t q f
  · exact EFLPasch.containsPasch_colorable size linear pasch

end EFL13Geometry
