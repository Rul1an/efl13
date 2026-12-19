module
public import EFL13.HighResults.Combine
public import EFL13.HighResults.S27
public import EFL13.BoxResults.S47
public import EFL13.Submission72
@[expose] public section
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_geometry72_26
    (low : ∀ n ∈ EFLBoxResults.S47.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLHighResults.S27.remaining, EFLOuter8.CanonicalOK n)
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingThree29 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_with_all_rank_five_keys (EFLOuter8.sufficient18 (EFLBoxResults.S47.complete low) (EFLHighResults.S27.complete high))
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceTwo30 Q sz lin cov (fun L h => (cap L h).trans (by decide)) mem with yes | rest
  · exact yes
  · rcases reduceThree29 Q sz lin cov (fun L h => (cap L h).trans (by decide)) rest with yes | last
    · exact yes
    · exact lower Q sz lin cov cap last a b small one nr
end Erdos19
