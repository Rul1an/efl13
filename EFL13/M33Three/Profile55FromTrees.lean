module
public import EFL13.M33Three.ProfileTwo36List
public import EFL13.M33Three.Profile56FourFrames
public import EFL13.M33Three.QuadCycleClosed36
@[expose] public section
namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

theorem thirteen_after_two36
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingTwo36 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → PureRestrictions Q →
      ((∀ L∈Q, L.card≤3) → count Q 3 = 10 → ∃ a b, OrderedHubs Q a b ∧
        (degree Q a,degree Q b) ∈ (linkedDegrees.erase (5,5)).erase (5,4) ∧
        ∃ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s) → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_56_four_frames
  intro Q sz lin cov cap mem a b small one nr pureQ linked
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (36,18,16,2,0)
  · simp only [row,Prod.mk.injEq] at eq
    apply EFLTwoQuadTypes.Actual.colour_cycles_36 sz _ lin cov eq.1.le eq.2.2.2.1
    intro L l
    have top := cap L l
    by_contra! hi
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    omega
  · exact remaining Q sz lin cov cap ((List.mem_erase_of_ne eq).mpr mem) a b small one nr pureQ linked
end Erdos19
