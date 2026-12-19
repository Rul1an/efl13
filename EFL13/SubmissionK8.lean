module
public import EFL13.SubmissionSupply
public import EFL13.Rank5Local.K8Small
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion

def smallPairProjection (Q : Family) : Prop :=
  count Q 5 = 1 ∧ count Q 4 ≤ 1 ∧ Q.card ≤ 39 ∧
  ∃ L ∈ Q, L.card = 5 ∧ EFLK8Star.pairSystem Q L ∧ ∃ a ∈ L, LL.r Q L a = 0

theorem thirteen_outside_small_pair_projections
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_eighty_profiles
  intro Q sz lin cov cap pending extra nc
  by_cases solved : smallPairProjection Q
  · obtain ⟨f,q,small,L,hl,h5,pairs,a,ah,unused⟩ := solved
    exact EFLK8Star.few_lines ⟨sz,lin,cov⟩ cap ⟨f,q⟩ hl h5 pairs a ah unused small
  · exact remaining Q sz lin cov cap pending extra nc solved

end Erdos19
