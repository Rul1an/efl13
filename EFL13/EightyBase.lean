module
public import EFL13.NextDec10.Pending80
public import EFL13.Rank5Local.Capacity
public import EFL13.Bridge
public import EFL13.Routes
public import EFL13.Mixed019
public import EFL13.Root022
public import EFL13.ExactToDual
public import EFL13.Reduced13
public import EFL13.LongLines
public import EFL13.Seven36
public import EFL13.FiveResult
public import EFL13.M65
public import EFL13.LowRank13
public import EFL13.AllFour
public import EFL13.M66
public import EFL13.M67
public import EFL13.Finset022
public import EFL13.Decode
public import EFL13.Interface
public import EFL13.FisherExtra
public import EFL13.FourResult
public import EFL13.CyclicResult
public import EFL13.F3Main
public import EFL13.M64.Final64
public import EFL13.LLRank7
public import EFL13.SkQ4
public import EFL13.SkOrbits
public import EFL13.SkTypesMain
public import EFL13.Outer.Catalog
public import EFL13.ExactTwentySix
public import EFL13.ExtraSkeletons
public import EFL13.C9Branch
public import EFL13.LongCensusCases
public import EFL13.C7Branch
public import EFL13.ShortNine.Range
public import EFL13.OuterNewCases
public import EFL13.AdditionalShortCases
public import EFL13.FiveAnchors.Result
public import EFL13.Rank6Branch
public import EFL13.ClosedExtra
@[expose] public section

/-! Private staging. The theorem below proves the implication from the dual assertion.
The unconditional declaration selected by comparator.json is still absent. -/

namespace Erdos19

theorem thirteen_of_dual (h : EFLBrug.DuaalKleurbaar 13) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  fun _ C => EFLBrug.chromaticNumber_eq_of_duaalKleurbaar C h

open EFL13Geometry EFL13Completion EFL13Reduced

private theorem of_global_colouring {Q : Family}
    (h : ∃ c, EFLPairs.Proper Q c) : Colorable Q := by
  obtain ⟨c,proper⟩ := h
  refine ⟨fun L => c L.val, ?_⟩
  intro L M ne meet
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩

/-- The dense end of the exact thirteen-point problem, including its endpoint at 65. -/
theorem exact_color_from_65 (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (lo : 65 ≤ Q.card) : Colorable Q := by
  apply of_global_colouring
  by_cases a : Q.card = 65
  · exact EFL65.color_65 Q size linear cover a
  by_cases b : Q.card = 66
  · exact EFL66.color_66 Q size linear cover b
  by_cases c : Q.card = 67
  · exact EFL67.color_67 Q size linear cover c
  by_cases d : Q.card = 68
  · exact EFL68.color_68 Q size linear cover d
  exact EFL70.Catalog.color_from_69 Q size linear cover (by omega)

/-- Lines of at most five points, and either two five-point lines with at least three four-point
lines or three five-point lines with at least one four-point line. Any number of triples. -/
def SkeletonTypes (Q : Family) : Prop :=
  (∀ L ∈ Q, L.card ≤ 5) ∧
    (count Q 5 = 2 ∧ 3 ≤ count Q 4 ∨ count Q 5 = 3 ∧ 1 ≤ count Q 4)

private theorem remaining_outer_range (m : Nat)
    (ranges : 13 ≤ m ∧ m ≤ 32 ∨ 55 ≤ m ∧ m ≤ 78)
    (above : ¬ m ≤ 26) (below : ¬ 65 ≤ m) (gap : m ≠ 64) :
    27 ≤ m ∧ m ≤ 32 ∨ 55 ≤ m ∧ m ≤ 63 := by omega

/-- Fixed-thirteen proof obligations with their geometric hypotheses. The first is the
still-needed part of the published reduced outside-range result. The next two cover the middle interval.
Each must be supplied by a proof to obtain the unconditional Challenge target. -/
theorem thirteen_of_case_colourings
    (outer : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      Reduced Q 12 → (27 ≤ Q.card ∧ Q.card ≤ 32 ∨ 55 ≤ Q.card ∧ Q.card ≤ 63) →
      (∀ L ∈ Q, L.card ≤ 6) → (Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5) →
      5 ≤ (EFLPairs.Exact13.longLines Q).card → (Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → OuterResidual Q →
      (Q.card ≤ 32 → ¬ certifiedAnchorShape (count Q 4) (count Q 5)) →
      ¬ EFLOuter.CertifiedProfile (count Q 3) (count Q 4) (count Q 5) (count Q 6) →
      ¬ geometricOuterCase Q → ¬ additionalShortCase Q → count Q 4 < 5 → Colorable Q)
    (long : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      37 ≤ Q.card → Q.card ≤ 54 → 5 ≤ (EFLPairs.Exact13.longLines Q).card → (∀ A ∈ Q, A.card ≤ 6) → (∃ A ∈ Q, A.card = 6) → count Q 4 < 5 → ¬ hasC9Anchor Q → ¬ knownC7Space Q → ¬ censusC7Space20 Q → ¬ hasC0Anchor Q → ¬ hasSmallC1Reserve Q → Colorable Q)
    (short : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      33 ≤ Q.card → Q.card ≤ 54 → 5 ≤ (EFLPairs.Exact13.longLines Q).card → (∀ A ∈ Q, A.card ≤ 5) →
      EFL13Arithmetic.ShortRoute (count Q 3) (count Q 4) (count Q 5) → count Q 4 ≠ 9 →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → ¬ certifiedAnchorShape (count Q 4) (count Q 5) →
      ¬ additionalShortCase Q → count Q 4 < 5 → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply clique_of_exact
  apply exact_of_ranges
  · intro Q size linear cover reduced ranges
    by_cases fiveQuads : 5 ≤ count Q 4
    · exact EFLFiveAnchors.five_quads_colorable size linear fiveQuads
    have quadCap : count Q 4 < 5 := Nat.lt_of_not_ge fiveQuads
    by_cases sparse : Q.card ≤ 26
    · exact exact_at_most_twenty_six Q size linear cover sparse
    by_cases dense : 65 ≤ Q.card
    · exact exact_color_from_65 Q size linear cover dense
    by_cases m64 : Q.card = 64
    · exact of_global_colouring (EFL64Geometry.color_64 Q size linear cover m64)
    by_cases four : (EFLPairs.Exact13.longLines Q).card ≤ 4
    · exact of_global_colouring (EFL4Long.color_at_most_four Q size linear four)
    by_cases tall : ∃ A ∈ Q, 8 ≤ A.card
    · exact EFL13.color Q size linear tall
    by_cases seven : ∃ A ∈ Q, A.card = 7
    · exact LL.rank7 Q size linear cover seven
    have cap : ∀ L ∈ Q, L.card ≤ 6 := by
      intro L hl
      by_contra h
      by_cases e : L.card = 7
      · exact seven ⟨L,hl,e⟩
      · exact tall ⟨L,hl,by omega⟩
    by_cases shortSparse : Q.card ≤ 32 ∧ ∃ A ∈ Q, 6 ≤ A.card
    · exact longLine13 Q (by omega) size linear cover shortSparse.2
    by_cases smallRank : Q.card ≤ 26 ∧ ∀ L ∈ Q, L.card ≤ 4
    · exact of_global_colouring (EFLLowRank13.color_up_to_26 Q size linear smallRank.2 smallRank.1)
    by_cases sk : SkeletonTypes Q
    · obtain ⟨small, type⟩ := sk
      exact EFLSK.skeleton_types_colour Q size linear small type
    by_cases extra : additionalShortCase Q
    · exact color_of_additional_short_case size linear cover extra
    by_cases geom : geometricOuterCase Q
    · exact color_of_geometric_outer_case Q size linear cover geom
    by_cases catalog : EFLOuter.CertifiedProfile (count Q 3) (count Q 4) (count Q 5) (count Q 6)
    · exact EFLOuter.color_of_certified catalog Q size linear cap rfl rfl rfl rfl
    have sparseCap (few : Q.card ≤ 32) : ∀ L ∈ Q, L.card ≤ 5 := by
      intro L hl
      by_contra h
      exact shortSparse ⟨few,L,hl,by omega⟩
    have sparseAnchor (few : Q.card ≤ 26) : ∃ A ∈ Q, 5 ≤ A.card := by
      by_contra! h
      exact smallRank ⟨few, fun L hl => by have := h L hl; omega⟩
    by_cases anchor : Q.card ≤ 32 ∧ certifiedAnchorShape (count Q 4) (count Q 5)
    · exact color_of_certified_anchor Q size linear (sparseCap anchor.1) anchor.2
    rcases low_cases Q size linear cover sparseCap sparseAnchor with done | residual
    · exact done
    · exact outer Q size linear cover reduced (remaining_outer_range Q.card ranges sparse dense m64) cap sparseCap (Nat.lt_of_not_ge four) sparseAnchor
        (EFLF3.three_fives_max Q linear) sk residual (fun low shape => anchor ⟨low,shape⟩) catalog geom extra quadCap
  intro Q size linear cover lo hi
  by_cases fiveQuads : 5 ≤ count Q 4
  · exact EFLFiveAnchors.five_quads_colorable size linear fiveQuads
  have quadCap : count Q 4 < 5 := Nat.lt_of_not_ge fiveQuads
  by_cases four : (EFLPairs.Exact13.longLines Q).card ≤ 4
  · exact of_global_colouring (EFL4Long.color_at_most_four Q size linear four)
  by_cases large : ∃ A ∈ Q, 6 ≤ A.card
  · by_cases few : Q.card ≤ 35
    · exact longLine13 Q few size linear cover large
    by_cases tall : ∃ A ∈ Q, 8 ≤ A.card
    · exact EFL13.color Q size linear tall
    by_cases seven : ∃ A ∈ Q, A.card = 7
    · exact LL.rank7 Q size linear cover seven
    have cap : ∀ A ∈ Q, A.card ≤ 6 := by
      intro A ha
      by_contra h
      by_cases e : A.card = 7
      · exact seven ⟨A, ha, e⟩
      · exact tall ⟨A, ha, by omega⟩
    have six_line : ∃ A ∈ Q, A.card = 6 := by
      obtain ⟨A, member, at_least⟩ := large
      exact ⟨A, member, by have := cap A member; omega⟩
    by_cases six : Q.card = 36
    · exact SixCyclic.color36 Q six size linear cover six_line
    exact color_after_known_census size linear cover
      (long Q size linear cover (by omega) hi (by omega) cap six_line quadCap)
  · have small : ∀ A ∈ Q, A.card ≤ 5 := by
      intro A ha
      by_contra h
      exact large ⟨A, ha, by omega⟩
    by_cases sk : SkeletonTypes Q
    · obtain ⟨_, type⟩ := sk
      exact EFLSK.skeleton_types_colour Q size linear small type
    by_cases anchor : certifiedAnchorShape (count Q 4) (count Q 5)
    · exact color_of_certified_anchor Q size linear small anchor
    by_cases extra : additionalShortCase Q
    · exact color_of_additional_short_case size linear cover extra
    by_cases nine : count Q 4 = 9
    · exact EFLShortQuadNine.short_nine_quads Q size linear cover lo small nine
    exact short Q size linear cover lo hi (by omega) small
      ((longOrShortRoute Q size linear cover lo hi).resolve_left large) nine
      (EFLF3.three_fives_max Q linear) sk anchor extra quadCap

/-- De eindstelling met de rang-6-tak ingevuld (Claude, 9 december 2026): alleen `outer` en
`short` zijn nog hypothesen. -/
theorem thirteen_of_outer_short
    (outer : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      Reduced Q 12 → (27 ≤ Q.card ∧ Q.card ≤ 32 ∨ 55 ≤ Q.card ∧ Q.card ≤ 63) →
      (∀ L ∈ Q, L.card ≤ 6) → (Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5) →
      5 ≤ (EFLPairs.Exact13.longLines Q).card → (Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → OuterResidual Q →
      (Q.card ≤ 32 → ¬ certifiedAnchorShape (count Q 4) (count Q 5)) →
      ¬ EFLOuter.CertifiedProfile (count Q 3) (count Q 4) (count Q 5) (count Q 6) →
      ¬ geometricOuterCase Q → ¬ additionalShortCase Q → count Q 4 < 5 → Colorable Q)
    (short : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      33 ≤ Q.card → Q.card ≤ 54 → 5 ≤ (EFLPairs.Exact13.longLines Q).card → (∀ A ∈ Q, A.card ≤ 5) →
      EFL13Arithmetic.ShortRoute (count Q 3) (count Q 4) (count Q 5) → count Q 4 ≠ 9 →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → ¬ certifiedAnchorShape (count Q 4) (count Q 5) →
      ¬ additionalShortCase Q → count Q 4 < 5 → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_of_case_colourings outer
    (fun Q size linear cover _ _ _ _ six _ _ _ _ _ _ => long_from_rank6 Q size linear cover six)
    short

/-- `thirteen_of_outer_short` met de extra gesloten deeltakken (`closedExtra`) uit de verplichtingen
gehaald (Claude, 9 december 2026). -/
theorem thirteen_of_open_cases
    (outer : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      Reduced Q 12 → (27 ≤ Q.card ∧ Q.card ≤ 32 ∨ 55 ≤ Q.card ∧ Q.card ≤ 63) →
      (∀ L ∈ Q, L.card ≤ 6) → (Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5) →
      5 ≤ (EFLPairs.Exact13.longLines Q).card → (Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → OuterResidual Q →
      (Q.card ≤ 32 → ¬ certifiedAnchorShape (count Q 4) (count Q 5)) →
      ¬ EFLOuter.CertifiedProfile (count Q 3) (count Q 4) (count Q 5) (count Q 6) →
      ¬ geometricOuterCase Q → ¬ additionalShortCase Q → count Q 4 < 5 →
      ¬ closedExtra Q → Colorable Q)
    (short : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      33 ≤ Q.card → Q.card ≤ 54 → 5 ≤ (EFLPairs.Exact13.longLines Q).card → (∀ A ∈ Q, A.card ≤ 5) →
      EFL13Arithmetic.ShortRoute (count Q 3) (count Q 4) (count Q 5) → count Q 4 ≠ 9 →
      count Q 5 ≤ 3 → ¬ SkeletonTypes Q → ¬ certifiedAnchorShape (count Q 4) (count Q 5) →
      ¬ additionalShortCase Q → count Q 4 < 5 → ¬ closedExtra Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_of_outer_short
    (fun Q size linear cover h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      by_cases hc : closedExtra Q
      · exact closedExtra_colorable size linear hc
      · exact outer Q size linear cover h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hc)
    (fun Q size linear cover h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
      by_cases hc : closedExtra Q
      · exact closedExtra_colorable size linear hc
      · exact short Q size linear cover h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hc)


/-- For the original graph formulation, a single coloring statement on this explicit list
of 80 ordinary profiles suffices. The two exclusions refer to previously colored subfamilies. -/
theorem thirteen_of_eighty_profiles
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_open_cases
  · intro Q sz lin cov _ ranges cap sparse many _ _ _ _ _ _ _ extra qcap noClose
    rcases ranges with ⟨_,hi⟩ | ⟨lo,hi⟩
    · by_cases s : Q.card ≤ 28
      · exact EFLNextDec10.exact_at_most_twenty_eight Q sz lin cov s
      · rcases EFLNextDec10.low_pending Q sz lin cov (by omega) hi with done | mem
        · exact done
        · exact remaining Q sz lin cov (sparse hi) (EFLNextDec10.fromLow mem) extra noClose
    · rcases EFLNextDec10.high_pending Q sz lin cov lo hi cap many qcap with done | ⟨mem,six⟩
      · exact done
      · have cap5 (L) (hl : L∈Q) : L.card ≤ 5 := by
          have le := cap L hl
          by_contra! h
          have e : L.card = 6 := by omega
          have pos : 0 < (Q.filter (·.card = 6)).card :=
            Finset.card_pos.mpr ⟨L,Finset.mem_filter.mpr ⟨hl,e⟩⟩
          change (Q.filter (·.card = 6)).card = 0 at six
          omega
        exact remaining Q sz lin cov cap5 (EFLNextDec10.fromHigh mem) extra noClose
  · intro Q sz lin cov lo hi _ cap _ _ fs _ _ extra qs nc
    rcases EFLNextDec10.middle_pending Q sz lin cov lo hi cap fs qs nc with done | mem
    · exact done
    · exact remaining Q sz lin cov cap (EFLNextDec10.fromMiddle mem) extra nc


end Erdos19
