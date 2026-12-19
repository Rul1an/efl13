module
public import EFL13.M33Three.ProfileAfter34
public import EFL13.M33Three.FifteenUnlinkedClosed
public import EFL13.M33Three.TenUnlinked
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion

/-- Restrictions on any surviving pure profile. The 15-triple row includes
the complete physical colouring of its equality case. -/
def PureRestrictions (Q : Family) : Prop := (∀ L ∈ Q, L.card ≤ 3) →
  (11 ≤ count Q 3 → Linked Q 2) ∧ (15 ≤ count Q 3 → Linked Q 3) ∧
  (19 ≤ count Q 3 → Linked Q 4) ∧
  (count Q 3 = 10 → (∀ p, degree Q p ≤ 5) ∧
    (¬ Linked Q 2 → (highPoints Q 2).card=2 ∨ (highPoints Q 2).card=3))

theorem restrict_pure {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cov : Covers Q) (openQ : ¬ Colorable Q) : PureRestrictions Q := by
  intro cap
  refine ⟨fun h => linked_of_count lin 2 (.inl ⟨rfl,h⟩),?_,
    fun h => linked_of_count lin 4 (.inr (.inr ⟨rfl,h⟩)),?_⟩
  · intro h
    by_cases t : count Q 3 = 15
    · by_contra absent
      exact openQ (fifteen_unlinked_colourable lin cov sz cap t absent)
    · exact linked_of_count lin 3 (.inr (.inl ⟨rfl,by omega⟩))
  · intro t
    have low (p) : degree Q p ≤ 5 := by
      by_contra! h
      have := degree_le_six lin p
      exact openQ (SixTripleStar.ten_triples_six_at_one_point lin sz cap t ⟨p,by omega⟩)
    exact ⟨low,fun apart => ten_hub_count lin t apart low⟩
end EFL13M33Three.Outside

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three.Outside

theorem thirteen_after_two34_linked
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingTwo34 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q →
      PureRestrictions Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two34
  intro Q sz lin cov cap member a b s one nr
  by_cases col : Colorable Q
  · exact col
  · exact remaining Q sz lin cov cap member a b s one nr (restrict_pure sz lin cov col)
end Erdos19
