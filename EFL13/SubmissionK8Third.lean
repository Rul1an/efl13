module
public import EFL13.K8Third.Alle
public import EFL13.Rank5Local.K8Fourth
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second EFLK8Third EFLK8Fourth

private theorem fourth_of_components (ms : List Nat) (ok : Admissible ms)
    (enough : 8 ≤ ∑ i : Fin 4, (bits ms i).card)
    (h : Complete (ms[0]?.getD 0) (ms[1]?.getD 0) (ms[2]?.getD 0)) :
    Colorable (EFLK8Packing.family ms) := by
  have hh := ok.length
  obtain _ | ⟨a,l⟩ := ms
  · simp at hh
  obtain _ | ⟨b,l⟩ := l
  · simp at hh
  obtain _ | ⟨c,l⟩ := l
  · simp at hh
  obtain _ | ⟨d,l⟩ := l
  · simp at hh
  obtain _ | ⟨e,l⟩ := l
  · exact h d ok enough
  · simp at hh

theorem thirteen_of_k8_fourth_subtrees
    (fourth : ∀ r s, (r,s) ∈ starts → ∀ t ∈ kids r s, Complete r s t)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_thirty_k8_pairs_and_remaining _ remaining
  intro ms ok root second total _ _ _ _
  obtain ⟨v,good,first,sec,third⟩ := normalize ok root second total
  let next := move v ms
  have legal : Admissible next := admissible_move v good ok
  have h0 := (at_move ok v 0 (by decide)).trans first
  have h1 := (at_move ok v 1 (by decide)).trans sec
  have h2 := at_move ok v 2 (by decide)
  have pairmem := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp firsts _ root) _ second)
  have short : (next[0]?.getD 0,next[1]?.getD 0) ∈ starts := by simpa only [next,h0,h1] using pairmem
  have row : next[2]?.getD 0 ∈ kids (next[0]?.getD 0) (next[1]?.getD 0) := by
    simpa only [next,h0,h1,h2] using third
  have enough : 8 ≤ ∑ i : Fin 4, (bits next i).card := by
    have e : Function.Injective (edgeAt v) := (packed v good).edge.injective
    simpa only [next,bits_move v ok,card_image_of_injective _ e] using total
  apply colour_of_move v good ok
  exact fourth_of_components next legal enough (fourth _ _ short _ row)

end Erdos19
