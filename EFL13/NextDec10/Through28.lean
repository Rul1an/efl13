module
public import EFL13.ExactTwentySix
public import EFL13.LowEndpoints
public import EFL13.LongLines
public import EFL13.F3Main
public import EFL13.FiveAnchors.Result
public import EFL13.SkTypesMain
public import EFL13.TwoFivesOneQuadAll.Result
public import EFL13.TwoFivesTwoQuads.Result
public import EFL13.ThreeFivesZeroQuad.Result
public import EFL13.F2Q0.ColorComplete
public import EFL13.M27.Result
public import EFL13.M26One.M28
public import EFL13.MixedLongDec10.Result2
public import EFL13.MixedLongDec10.Result3
public import EFL13.MixedLongDec10.Result4
public import EFL13.MixedLongDec10.PureFour
public import EFL13.NextDec10.CoverOneFiveOneQuad
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

private theorem at_most_one_long {Q : Family} (cap : ∀ L ∈ Q, L.card ≤ 5)
    (q0 : count Q 4 = 0) (f1 : count Q 5 = 1) :
    (Q.filter (4 ≤ ·.card)).card ≤ 2 := by
  have sub : Q.filter (4 ≤ ·.card) ⊆ Q.filter (·.card = 4) ∪ Q.filter (·.card = 5) := by
    intro L h
    obtain ⟨hl,lo⟩ := mem_filter.mp h
    have hi := cap L hl
    by_cases four : L.card = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,four⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,by omega⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ count Q 4 + count Q 5 at bd
  omega

private theorem through28_core (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (lo : 27 ≤ Q.card) (hi : Q.card ≤ 28)
    (fourQuadsOnly : (∀ L ∈ Q, L.card ≤ 5) → count Q 5 = 0 → count Q 4 = 4 → Colorable Q) :
    Colorable Q := by
  by_cases large : ∃ A ∈ Q, 6 ≤ A.card
  · exact longLine13 Q (by omega) size lin cover large
  have cap (L : Line) (hl : L ∈ Q) : L.card ≤ 5 := by
    by_contra! h
    exact large ⟨L,hl,h⟩
  by_cases quadLarge : 5 ≤ count Q 4
  · exact EFLFiveAnchors.five_quads_colorable size lin quadLarge
  have fiveSmall := EFLF3.three_fives_max Q lin
  by_cases sk : (count Q 5 = 2 ∧ 3 ≤ count Q 4) ∨ (count Q 5 = 3 ∧ 1 ≤ count Q 4)
  · exact EFLSK.skeleton_types_colour Q size lin cap sk
  rcases low_cases Q size lin cover (fun _ => cap) (fun h => False.elim (by omega)) with done | residual
  · exact done
  have parity := (residual (by omega)).2.1
  obtain ⟨lines,pairs⟩ := rank_five_counts size lin cover cap
  let p := count Q 2
  let t := count Q 3
  let q := count Q 4
  let f := count Q 5
  change p + t + q + f = Q.card at lines
  change p + 3*t + 6*q + 10*f = 78 at pairs
  change ¬ 5 ≤ q at quadLarge
  change f ≤ 3 at fiveSmall
  change ¬ (f = 2 ∧ 3 ≤ q ∨ f = 3 ∧ 1 ≤ q) at sk
  have parity' : 0 < q → t + f + 5 ≤ Q.card := parity.1
  have signatures :
    (p = 6 ∧ t = 18 ∧ q = 3 ∧ f = 0) ∨ (p = 5 ∧ t = 21 ∧ q = 0 ∧ f = 1) ∨
    (f = 1 ∧ q = 2) ∨ (f = 1 ∧ q = 4) ∨ (f = 2 ∧ q = 1) ∨ (f = 3 ∧ q = 0) ∨
    (p = 3 ∧ t = 25 ∧ q = 0 ∧ f = 0) ∨ (p = 6 ∧ t = 20 ∧ q = 2 ∧ f = 0) ∨
    (p = 8 ∧ t = 18 ∧ q = 1 ∧ f = 1) ∨ (f = 0 ∧ q = 4) ∨ (f = 2 ∧ q = 0) ∨
    (f = 1 ∧ q = 3) ∨ (f = 2 ∧ q = 2) := by
    have q4 : q ≤ 4 := by omega
    interval_cases f <;> interval_cases q <;> simp_all <;> omega
  rcases signatures with ⟨hp,ht,hq,hf⟩ | ⟨hp,ht,hq,hf⟩ | ⟨hf,hq⟩ | ⟨hf,hq⟩ |
    ⟨hf,hq⟩ | ⟨hf,hq⟩ | ⟨hp,ht,hq,hf⟩ | ⟨hp,ht,hq,hf⟩ |
    ⟨hp,ht,hq,hf⟩ | ⟨hf,hq⟩ | ⟨hf,hq⟩ | ⟨hf,hq⟩ | ⟨hf,hq⟩
  · exact EFLM27Structural.m27_p6_t18_q3_f0_colorable Q size lin cover cap hp ht hq hf
  · exact EFLM26OneQuad.color_small_pair_and_long Q ⟨size,lin,cover⟩
      hp.le ht.le (at_most_one_long cap hq hf)
  · exact EFLMixedLong.oneFive2 size lin cap hf hq
  · exact EFLMixedLong.oneFive4 size lin cap hf hq
  · exact EFLTwoFivesOneQuadAll.two_fives_one_quad Q size lin cap hf hq
  · exact EFLThreeFivesZeroQuad.three_fives_no_quad Q size lin cap hf hq
  · exact EFLM26OneQuad.m28_p3_t25_q0_f0_colorable Q size lin cover cap hp ht hq hf
  · exact EFLM27Structural.m28_p6_t20_q2_f0_colorable Q size lin cover cap hp ht hq hf
  · exact m28_p8_t18_q1_f1_colorable Q size lin cover cap hp ht hq hf
  · exact fourQuadsOnly cap hf hq
  · exact EFLF2Q0.f2q0_colorable size lin cap hf hq
  · exact EFLMixedLong.oneFive3 size lin cap hf hq
  · exact EFLTwoFivesTwoQuads.two_fives_two_quads Q size lin cap hf hq

/-- The arithmetic at twenty-seven lines rules out the four-quad case. -/
theorem exact_at_twenty_seven (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (eq : Q.card = 27) : Colorable Q := by
  apply through28_core Q size lin cover (by omega) (by omega)
  intro cap five quads
  obtain ⟨lines,pairs⟩ := rank_five_counts size lin cover cap
  omega

/-- All exact linear spaces on thirteen points with twenty-seven or twenty-eight lines. -/
theorem exact_at_twenty_seven_or_eight (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (lo : 27 ≤ Q.card) (hi : Q.card ≤ 28) :
    Colorable Q :=
  through28_core Q size lin cover lo hi (EFLMixedLong.fourQuadsOnly size lin)

/-- Every exact thirteen-point space with at most twenty-eight lines has a proper thirteen-colouring. -/
theorem exact_at_most_twenty_eight (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hi : Q.card ≤ 28) : Colorable Q := by
  by_cases lo : Q.card ≤ 26
  · exact exact_at_most_twenty_six Q size lin cover lo
  · exact exact_at_twenty_seven_or_eight Q size lin cover (by omega) hi

end EFLNextDec10
