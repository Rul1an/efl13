module
public import EFL13.SubmissionK8All
public import EFL13.Submission79
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_of_seventy_nine_outside_k8
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → Pending79 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_outside_one_unused_k8
  intro Q sz lin cov cap mem a b small one
  rcases reduce79 Q sz lin cov cap mem with done | pending
  · exact done
  · exact remaining Q sz lin cov cap pending a b small one
end Erdos19
