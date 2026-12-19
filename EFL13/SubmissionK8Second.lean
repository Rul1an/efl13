module
public import EFL13.SubmissionK8Transport
public import EFL13.K8Second.R1All
public import EFL13.K8Second.R132All
public import EFL13.K8Second.R8720All
public import EFL13.K8Second.R297024All
@[expose] public section

namespace EFLK8Second
open EFLK8Rows EFLK8Transport

def children : Nat → List Nat
  | 1 => R1.children
  | 132 => R132.children
  | 8720 => R8720.children
  | 297024 => R297024.children
  | _ => []

theorem normalizeSecond (ok : Admissible ms) (h : ms[0]?.getD 0 ∈ FirstOrbit.initialCodes) :
    HasRoute (ms[0]?.getD 0) (ms[1]?.getD 0) (children (ms[0]?.getD 0)) := by
  simp only [FirstOrbit.initialCodes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h
  · rw [h]; exact R1.routes ok h
  · rw [h]; exact R132.routes ok h
  · rw [h]; exact R8720.routes ok h
  · rw [h]; exact R297024.routes ok h

theorem at_move (ok : Admissible ms) (p j : Nat) (hj : j < 4) :
    (move p ms)[j]?.getD 0 = moveWord p (ms[j]?.getD 0) := by
  have bound : j < ms.length := by rwa [ok.length]
  simp [move,List.getElem?_eq_getElem bound]

end EFLK8Second

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second

/-- After normalization only the 39 listed first/second row pairs require a continuation. -/
theorem thirteen_of_k8_second_and_remaining
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       ms[1]?.getD 0 ∈ children (ms[0]?.getD 0) →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (EFLK8Packing.family ms).card ≤ 54 →
       ¬ closedOrbit ms → Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_outside_k8_prefix_orbit _ remaining
  intro ms ok root sum size _ _
  obtain ⟨p,h,fix,second⟩ := normalizeSecond ok root
  have moved := admissible_move p h ok
  have first := (at_move ok p 0 (by decide)).trans fix
  apply colour_of_move p h ok
  by_cases hit : closedOrbit (move p ms)
  · exact closedOrbit_colour moved hit
  apply catalogue _ moved (first.symm ▸ root) _ _ ((size_move p h ok).symm ▸ size) hit
  · rw [first,at_move ok p 1 (by decide)]
    exact second
  · have inj : Function.Injective (edgeAt p) := (packed p h).edge.injective
    simpa only [bits_move p ok,card_image_of_injective _ inj] using sum

end Erdos19
