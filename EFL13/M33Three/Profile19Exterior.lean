module
public import EFL13.M33Three.Profile19
public import EFL13.M33Three.QuadNineLimits
@[expose] public section

namespace Erdos19.Profile19Exterior
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Needed := TwoCut.Cases Profile19.pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧ QuadNine.Bounded Q)

theorem reduce {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5) (mem : TwoCut.row Q ∈ Profile19.pending) :
    Colorable Q ∨ QuadNine.Bounded Q := by
  rw [Profile19.exactRows] at mem
  have check : ∀ r ∈ Vacancy.Flex.Step19.residual,
      8 ≤ r.2.2.1 ∧ r.2.2.2.1 ≤ 1 ∧ r.2.2.2.2 = 0 := by decide +kernel
  obtain ⟨many,h4,h5⟩ : 8 ≤ count Q 3 ∧ count Q 4 ≤ 1 ∧ count Q 5 = 0 := check _ mem
  exact QuadNine.limits sz lin cov cap many h4 h5

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile19.graph
  intro Q sz lin cov cap mem a b c d e f
  rcases reduce sz lin cov cap mem with done | bound
  · exact done
  exact remaining Q sz lin cov cap mem a b c d e ⟨f.1,f.2.1,f.2.2,bound⟩

end Erdos19.Profile19Exterior
