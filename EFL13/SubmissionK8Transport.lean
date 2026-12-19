module
public import EFL13.SubmissionK8Catalog
public import EFL13.Rank5Local.K8Orbit
@[expose] public section

namespace EFLK8Transport
open EFLK8Rows EFLK8Packing

/-- This predicate has no restriction on the fourth row of the transported encoding. -/
def closedOrbit (ms : List Nat) : Prop :=
  ∃ p, Function.Injective (vertexAt p) ∧ ∃ n, move p ms = [132,258,8193,n]

theorem closedOrbit_colour (ok : Admissible ms) (hc : closedOrbit ms) : EFL13Completion.Colorable (family ms) := by
  obtain ⟨p,h,n,e⟩ := hc
  apply colour_of_move p h ok
  have valid := admissible_move p h ok
  rw [e] at valid ⊢
  exact EFLK8Prefix315.all_coloured n valid

theorem exchanged (n : Nat) : closedOrbit [132,8193,258,n] := by
  refine ⟨16434768,by decide +kernel,moveWord 16434768 n,?_⟩
  have hs : move 16434768 [132,8193,258] = [132,258,8193] := by decide +kernel
  exact congrArg (· ++ [moveWord 16434768 n]) hs

end EFLK8Transport

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport

theorem thirteen_outside_k8_prefix_orbit
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (EFLK8Packing.family ms).card ≤ 54 →
       (∀ n, ms ≠ [132,258,8193,n]) → ¬ closedOrbit ms →
       Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_k8_catalogue_and_remaining _ remaining
  intro ms ok root total size old
  by_cases hc : closedOrbit ms
  · exact closedOrbit_colour ok hc
  · exact catalogue ms ok root total size old hc

end Erdos19
