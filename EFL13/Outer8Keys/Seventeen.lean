module
public import EFL13.Outer8Keys.S13
public import EFL13.Submission75Eighteen
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLMask
def n13 : Nat × List Nat := (13,[7,25,42,52,76,210,33,65,129,132,136,96,160])
theorem closed13 : KeyOK n13 := by
  have hn : n13 ∈ lowSpaces := by decide +kernel
  apply key_of_canonical hn
  intro k valid g pending
  have lim := limits hn k _ (base_mem _ _) (raw_owner hn k g) pending
  have fix := unmarked_large lim (q := 210) (by decide +kernel) (by decide +kernel)
  exact good13 _ (canonical_contains _ k 0 valid fix)
def remaining17 := remaining18.erase n13
theorem count_remaining17 : remaining17.length = 17 ∧ (remaining17.map Prod.fst).Nodup := by decide +kernel
theorem with17 (h : ∀ n ∈ remaining17, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  intro n hn
  by_cases eq : n=n13
  · exact eq ▸ closed13
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLOuter8Keys
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_five31_with_seventeen (low : ∀ n ∈ EFLOuter8Keys.remaining17, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingFive31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_after_five31_with_eighteen (EFLOuter8Keys.with17 low) remaining
end Erdos19
