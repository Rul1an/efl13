module
public import EFL13.Rank5Local.ExteriorChoice
public import EFL13.EightyBase
public import EFL13.Rank5Local.SupplyWitness
public import EFL13.Rank5Local.CyclicSupply
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion
private theorem pending_shapes {F : Family} (h : EFLNextDec10.Pending80 F) :
    count F 5 = 0 ∨ (count F 5 = 1 ∧ count F 4 ≤ 1) := by
  have check : EFLNextDec10.remainingProfiles.all (fun r =>
    decide (r.2.2.2.2 = 0 ∨ (r.2.2.2.2 = 1 ∧ r.2.2.2.1 ≤ 1))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

theorem split_profile_counts :
    (EFLNextDec10.remainingProfiles.filter (fun r => r.2.2.2.2 = 0)).length = 54 ∧
    (EFLNextDec10.remainingProfiles.filter (fun r => r.2.2.2.2 = 1)).length = 26 := by decide +kernel

/-- It suffices to colour the remaining rank-at-most-four families and to produce
either an uncoloured transport certificate or a single-anchor certificate in rank five. -/
theorem thirteen_of_rank_four_and_supply
    (four : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → Colorable Q)
    (five : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      count Q 5 = 1 → count Q 4 ≤ 1 → ¬ additionalShortCase Q → ¬ closedExtra Q →
      Nonempty (EFLSupplyReserve.Transport Q) ∨ Nonempty (EFLSupplyReserve.OneStar Q)) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_eighty_profiles
  intro Q sz lin cov max5 pending extra nc
  rcases pending_shapes pending with zero | small
  · apply four Q sz lin cov _ pending extra nc
    intro M hm
    have le := max5 M hm
    by_contra! h
    have pos : 0 < (Q.filter (·.card = 5)).card := card_pos.mpr ⟨M,mem_filter.mpr ⟨hm,by omega⟩⟩
    change (Q.filter (·.card = 5)).card = 0 at zero
    omega
  · have g : LL.Space Q := ⟨sz,lin,cov⟩
    rcases five Q sz lin cov max5 pending small.1 small.2 extra nc with hw | hw
    · obtain ⟨w⟩ := hw
      exact w.colorable g max5 small
    · obtain ⟨w⟩ := hw
      exact w.colorable g max5 small

/-- The geometric task may fix a five and two exterior points, then use an arbitrary
proper local six-colouring. The Pasch alternative is discharged on the original family. -/
theorem thirteen_of_rank_four_and_local_extension
    (four : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → Colorable Q)
    (five : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      count Q 5 = 1 → count Q 4 ≤ 1 → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ∃ L ∈ Q, L.card = 5 ∧ ∃ u v : Fin 13, u ∉ L ∧ v ∉ L ∧ u ≠ v ∧
        ∀ init : LL.Line → Fin 6, EFLSupplyRecolor.Proper (EFLSupplyReserve.hy Q L u v) init →
          Nonempty (EFLSupplyReserve.Transport Q) ∨ Nonempty (EFLSupplyReserve.OneStar Q)) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_eighty_profiles
  intro Q sz lin cov max5 pending extra nc
  rcases pending_shapes pending with zero | small
  · apply four Q sz lin cov _ pending extra nc
    intro M hm
    have le := max5 M hm
    by_contra! h
    have pos : 0 < (Q.filter (·.card = 5)).card := card_pos.mpr ⟨M,mem_filter.mpr ⟨hm,by omega⟩⟩
    change (Q.filter (·.card = 5)).card = 0 at zero
    omega
  · have g : LL.Space Q := ⟨sz,lin,cov⟩
    obtain ⟨L,hl,l5,u,v,hu,hv,uv,extend⟩ := five Q sz lin cov max5 pending small.1 small.2 extra nc
    rcases EFLPasch.six_actual g max5 hl l5 hu hv uv with done | ⟨cy,pr⟩
    · exact done
    · rcases extend cy pr with hw | hw
      · exact hw.elim (fun w => w.colorable g max5 small)
      · exact hw.elim (fun w => w.colorable g max5 small)

end Erdos19
