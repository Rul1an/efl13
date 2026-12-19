module
public import EFL13.SubmissionK8Second
public import EFL13.K8Case41.N132_50331906
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second

theorem thirteen_outside_k8_pair41
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       ms[1]?.getD 0 ∈ children (ms[0]?.getD 0) →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (EFLK8Packing.family ms).card ≤ 54 →
       ¬ closedOrbit ms → ms.take 2 ≠ [132,50331906] → Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_k8_second_and_remaining _ remaining
  intro ms ok root second sum size outside
  by_cases hit : ms.take 2 = [132,50331906]
  · have eq : [132,50331906] ++ ms.drop 2 = ms := by rw [← hit,List.take_append_drop]
    exact eq ▸ EFLK8Case41.N132_50331906.complete (ms.drop 2) (eq.symm ▸ ok)
  · exact catalogue ms ok root second sum size outside hit

end Erdos19
