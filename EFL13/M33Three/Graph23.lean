module
public import EFL13.M33Three.GraphProfiles
public import EFL13.M33Three.Pending23
@[expose] public section

namespace Erdos19
open EFL13M33Three EFL13M33Stars EFLNextDec10 EFL13Geometry EFL13Completion

theorem thirteen_with_23_three_quad_roots
    (shared : ∀ T ∈ pending23, CoreSol (decoded T))
    (other : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) →
      (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ otherProfiles →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_three_quad_partition _ other
  intro T hT
  by_cases eq : T = EFLM33Root23.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root23.physical
  · exact shared T ((List.mem_erase_of_ne eq).2 hT)

end Erdos19
