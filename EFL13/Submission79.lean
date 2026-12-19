module
public import EFL13.EightyBase
public import EFL13.NextDec10.Pending79
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_of_seventy_nine_profiles
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → Pending79 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_eighty_profiles
  intro Q sz lin cov cap mem a b
  rcases reduce79 Q sz lin cov cap mem with done | pending
  · exact done
  · exact remaining Q sz lin cov cap pending a b
end Erdos19
