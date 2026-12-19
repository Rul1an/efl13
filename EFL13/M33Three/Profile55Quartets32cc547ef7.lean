module
public import EFL13.M33Three.Profile55FromTrees
public import EFL13.M33Three.TenLinkedTwoDegrees
public import EFL13.M33Three.TenQuartetTransfer32cc547ef7
@[expose] public section
namespace Erdos19.Profile55Quartets32cc547ef7
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def otherRows := afterTwo36.erase (58,48,10,0,0)
theorem partition : afterTwo36.length=55 ∧ otherRows.length=54 ∧ otherRows.Nodup ∧
    (58,48,10,0,0) ∈ afterTwo36 := by decide +kernel

theorem ten (books : TenQuartetTransfer32cc547ef7.Books) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3) : Colorable Q := by
  apply ten_from_two_linked_classes lin t sz cap
  intro a b h mem s hs frame
  exact TenQuartetTransfer32cc547ef7.reduce lin t sz cap h mem hs frame books

theorem graph
    (books : TenQuartetTransfer32cc547ef7.Books)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ otherRows →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → PureRestrictions Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  apply thirteen_after_two36
  intro Q sz lin cov cap mem a b small one nr pure _
  by_cases eq : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)=(58,48,10,0,0)
  · simp only [Prod.mk.injEq] at eq
    apply ten books lin eq.2.2.1 sz
    intro L hl
    have top := cap L hl
    by_contra! hi
    have four : L.card=4 ∨ L.card=5 := by omega
    rcases four with h|h
    · have positive : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,h⟩⟩
      omega
    · have positive : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,h⟩⟩
      omega
  · exact remaining Q sz lin cov cap ((List.mem_erase_of_ne eq).mpr mem) a b small one nr pure
end Erdos19.Profile55Quartets32cc547ef7
