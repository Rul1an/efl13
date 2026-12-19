module
public import EFL13.SevenPalette.Used
public import EFL13.M32Double.Result
public import EFL13.Submission72Geometry26
@[expose] public section
namespace Erdos19
open EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry EFLRainbow8
theorem thirteen_after_used69
    (low : ∀ n ∈ EFLBoxResults.S47.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLHighResults.S27.remaining, n ≠ space68 → CanonicalOK n)
    (k8 : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
      PendingAfter36 (keyFamily edges k) → overloaded k → Sparse k → count (keyFamily edges k) 3 ≤ 17 → (∃ i, (assigned k i).card = 0) → Colorable (keyFamily edges k))
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingTwo32 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_geometry72_26 low _ ?_
  · intro n hn
    by_cases eq : n=space68
    · subst n
      apply key_sparse
      intro k valid g pend overflow sp count3
      by_cases unused : ∃ i, (assigned k i).card = 0
      · exact k8 k valid g pend overflow sp count3 unused
      · have own := all_owner inAtlas k g
        apply EFLSeven.all_used k
        · exact fun m hm n hn => disjoint_digits (all_bound space68 inAtlas) g own hm hn
        · exact fun i => Nat.pos_of_ne_zero (fun h => unused ⟨i,h⟩)
    · exact high n hn eq
  · intro Q sz lin cov cap mem a b small one nr
    rcases reduceMixed30 Q sz lin cov mem with yes | r30
    · exact yes
    rcases reduceLast31 Q sz lin cov r30 with yes | r31
    · exact yes
    rcases reduceTwo32 Q sz lin cov (fun L h => (cap L h).trans (by decide)) r31 with yes | r32
    · exact yes
    exact lower Q sz lin cov cap r32 a b small one nr
end Erdos19
