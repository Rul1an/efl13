module
public import EFL13.SubmissionK8Case41
public import EFL13.K8Case41.N1_297024
public import EFL13.K8Case41.N132_297024
public import EFL13.K8Case41.N132_4204608
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second

def perfectPairs : List (List Nat) := [[132,50331906],[1,297024],[132,297024],[132,4204608]]

theorem thirteen_outside_four_perfect_pairs
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       ms[1]?.getD 0 ∈ children (ms[0]?.getD 0) →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (EFLK8Packing.family ms).card ≤ 54 →
       ¬ closedOrbit ms → ms.take 2 ∉ perfectPairs → Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_outside_k8_pair41 _ remaining
  intro ms ok root second sum size outside previous
  by_cases hit : ms.take 2 ∈ perfectPairs
  · have applyCase (pre : List Nat) (done : EFLK8Node.Done pre) (eq : ms.take 2 = pre) :
        Colorable (EFLK8Packing.family ms) := by
      have hh : pre ++ ms.drop 2 = ms := by rw [← eq,List.take_append_drop]
      exact hh ▸ done (ms.drop 2) (hh.symm ▸ ok)
    simp only [perfectPairs,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with e | e | e | e
    · exact (previous e).elim
    · exact applyCase _ EFLK8Case41.N1_297024.complete e
    · exact applyCase _ EFLK8Case41.N132_297024.complete e
    · exact applyCase _ EFLK8Case41.N132_4204608.complete e
  · exact catalogue ms ok root second sum size outside hit

end Erdos19
