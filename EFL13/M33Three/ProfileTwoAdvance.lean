module
public import EFL13.M33Three.ProfileTwoCut
@[expose] public section

namespace EFLNextDec10.TwoCut
open EFL13Geometry EFL13Completion Finset

/-- Keep the six side conditions in the order used by the graph theorem. -/
def Cases (rows : List Row) (A B C D E F : Family → Prop) : Prop :=
  ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
    (∀ a∈Q, a.card≤5) → row Q ∈ rows → ¬ A Q → ¬ B Q → ¬ C Q →
    ¬ D Q → ¬ E Q → F Q → Colorable Q

theorem advance {P : Prop} {A B C D E F : Family → Prop} {n : Nat}
    (previous : Cases other A B C D E F → P) (sol : through n)
    (remaining : Cases (rest n other) A B C D E F) : P := by
  apply previous
  intro Q sz lin cov cap mem a b c d e f
  rcases step sol sz lin cov cap mem with done | pending
  · exact done
  · exact remaining Q sz lin cov cap pending a b c d e f

set_option maxRecDepth 8192 in
set_option maxSynthPendingDepth 64 in
theorem second :
    rest 40 afterTwo36 = (rest 38 afterTwo36).erase (40,24,14,2,0) ∧
    (rest 40 afterTwo36).length = 53 ∧ (rest 40 afterTwo36).Nodup ∧
    rest 40 other = (rest 38 other).erase (40,24,14,2,0) ∧
    (rest 40 other).length = 52 ∧ (rest 40 other).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
end EFLNextDec10.TwoCut
