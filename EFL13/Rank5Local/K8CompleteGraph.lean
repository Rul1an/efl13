module
public import EFL13.Rank5Local.K8TwoGraph
public import EFL13.Rank5Local.K8ExistingCatalogue
public import EFL13.Rank5Local.K8PendingLimit
public import EFL13.Rank5Local.K8RealRows
@[expose] public section
namespace EFLK8Complete
open Finset EFLK8KeyGeometry EFLRainbow8 EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry

/-- All five anchor occupancy patterns in a K₈ exterior with at most 54 lines. -/
theorem key (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    (limit : (keyFamily edges k).card ≤ 54) : Colorable (keyFamily edges k) := by
  classical
  let Z := univ.filter (fun i : Fin 5 => (assigned k i).card = 0)
  by_cases z : Z.card = 0
  · apply EFLSeven.all_used k (EFLK8KeyBudget.key_legal k g)
    intro i
    by_contra! h
    have e : (assigned k i).card = 0 := by omega
    have pos : 0 < Z.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    omega
  by_cases one : Z.card = 1
  · exact EFLK8OneCatalogue.one_unused _ g (key_one_of_count k limit one)
  by_cases many : 3 ≤ Z.card
  · obtain ⟨_,L,mem,five,pairs,three⟩ := key_three k limit many
    exact EFLK8ThreeResult.three_unused g mem five pairs three limit
  have split : Z.card + (univ.filter (fun i : Fin 5 => ¬(assigned k i).card = 0)).card = 5 :=
    (card_filter_add_card_filter_not _).trans (by decide)
  have size : (univ.filter (fun i : Fin 5 => ¬ (assigned k i).card = 0)).card = 3 := by omega
  apply EFLK8Owners.two_unused_key k g limit
  simpa only [card_ne_zero] using size

theorem pending_key (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k)) (pend : PendingAfter36 (keyFamily edges k)) :
    Colorable (keyFamily edges k) := by
  apply key k g
  apply EFLK8KeyBudget.pending_limit _ pend
  exact (EFLK8LineCount.shape g (base_mem k) baseCard (key_pairs k)).1
theorem canonical68 : CanonicalOK space68 := by
  intro k valid g pend
  exact pending_key k g pend

end EFLK8Complete

namespace Erdos19
open Finset EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry EFLRainbow8
theorem thirteen_after_complete_k8
    (low : ∀ n ∈ EFLBoxResults.S47.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLHighResults.S27.remaining, n ≠ space68 → CanonicalOK n)
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingTwo32 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_used69 low high _ lower
  intro k valid g pend overflow sparse triples unused
  exact EFLK8Complete.pending_key k g pend
end Erdos19
