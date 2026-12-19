module
public import EFL13.SubmissionK8
public import EFL13.Rank5Local.K8FirstOrbit
public import EFL13.K8Prefix315.Volledig
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows

/-- The case with one unused anchor represented by the finite four-mask census. -/
def oneUnusedPairProjection (Q : Family) : Prop :=
  Q.card ≤ 54 ∧ ∃ L ∈ Q, L.card = 5 ∧ EFLK8Star.pairSystem Q L ∧
    ∃ u ∈ L, LL.r Q L u = 0 ∧ ∀ a ∈ L, a ≠ u → LL.r Q L a ≠ 0

/-- The numerical catalogue and the remaining geometric cases suffice for the graph theorem. -/
theorem thirteen_of_k8_catalogue_and_remaining
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (EFLK8Packing.family ms).card ≤ 54 →
       (∀ n, ms ≠ [132,258,8193,n]) →
       Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_outside_small_pair_projections
  intro Q sz lin cov cap pending extra nc few
  by_cases found : oneUnusedPairProjection Q
  · obtain ⟨le,L,hl,five,pairs,u,hu,empty,others⟩ := found
    obtain ⟨p,ms,h,root,total,eq⟩ := FirstOrbit.firstCode ⟨sz,lin,cov⟩ hl five pairs u hu empty others
    have size : (EFLK8Packing.family ms).card ≤ 54 := by
      rw [eq,EFL13RankSixCatalogue.permFamily,card_image_of_injective _ (map_injective _)]
      exact le
    apply EFL13RankSixCatalogue.colorable_of_permFamily p
    rw [← eq]
    by_cases hit : ∃ n, ms = [132,258,8193,n]
    · obtain ⟨n,rfl⟩ := hit
      exact EFLK8Prefix315.all_coloured n h
    · exact catalogue ms h root (total le) size (fun n e => hit ⟨n,e⟩)
  · exact remaining Q sz lin cov cap pending extra nc few found

end Erdos19
