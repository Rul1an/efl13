module
public import EFL13.Rank5Local.K8ThreeResult
public import EFL13.SevenPalette.Graph
@[expose] public section

namespace Erdos19
open Finset EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry EFLRainbow8

/-- A five-point line whose exterior is K₈ and at least three anchors carry no exterior pair. -/
def threeUnusedCase (Q : Family) :=
  Q.card ≤ 54 ∧ ∃ L ∈ Q, L.card = 5 ∧ EFLK8Star.pairSystem Q L ∧
    3 ≤ (L.filter (fun a => LL.r Q L a = 0)).card

theorem thirteen_after_three_unused69
    (low : ∀ n ∈ EFLBoxResults.S47.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLHighResults.S27.remaining, n ≠ space68 → CanonicalOK n)
    (k8 : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
      PendingAfter36 (keyFamily edges k) → overloaded k → Sparse k → count (keyFamily edges k) 3 ≤ 17 →
      (∃ i, (assigned k i).card = 0) → ¬threeUnusedCase (keyFamily edges k) → Colorable (keyFamily edges k))
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingTwo32 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_used69 low high _ lower
  intro k valid g pend overflow sp triples unused
  by_cases h : threeUnusedCase (keyFamily edges k)
  · obtain ⟨limit,L,mem,five,pairs,three⟩ := h
    exact EFLK8ThreeResult.three_unused g mem five pairs three limit
  · exact k8 k valid g pend overflow sp triples unused h
end Erdos19
