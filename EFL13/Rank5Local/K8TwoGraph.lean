module
public import EFL13.Rank5Local.K8ThreeGraph
public import EFL13.Rank5Local.K8Layout
@[expose] public section
namespace Erdos19
open Finset EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry EFLRainbow8

theorem thirteen_after_two_unused69
    (low : ∀ n ∈ EFLBoxResults.S47.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLHighResults.S27.remaining, n ≠ space68 → CanonicalOK n)
    (k8 : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
      PendingAfter36 (keyFamily edges k) → overloaded k → Sparse k → count (keyFamily edges k) 3 ≤ 17 →
      (∃ i, (assigned k i).card = 0) → ¬threeUnusedCase (keyFamily edges k) →
      ¬((keyFamily edges k).card ≤ 54 ∧ (univ.filter (fun a : Fin 5 => (assigned k a).Nonempty)).card = 3) →
      Colorable (keyFamily edges k))
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingTwo32 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_three_unused69 low high _ lower
  intro k valid g pend overflow sp triples unused prev
  by_cases h : (keyFamily edges k).card ≤ 54 ∧ (univ.filter (fun a : Fin 5 => (assigned k a).Nonempty)).card = 3
  · exact EFLK8Owners.two_unused_key k g h.1 h.2
  · exact k8 k valid g pend overflow sp triples unused prev h
end Erdos19
