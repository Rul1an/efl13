module
public import EFL13.M33Three.Profile32Sharp
public import EFL13.M33Three.LeafPentSolved
@[expose] public section

namespace Erdos19.Profile32Round
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def Eleven (Q : Family) :=
  (∀ L ∈ Q, L.card ≤ 3) → count Q 3 = 11 → Regular.Leaf.Pent.joinedFour Q

def Needed := TwoCut.Cases Profile32.pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧ Eleven Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile32Sharp.graph
  intro Q sz lin cov cap mem a b c d e f
  by_cases done : Colorable Q
  · exact done
  exact remaining Q sz lin cov cap mem a b c d e
    ⟨f.1,f.2.1,f.2.2,fun small t => Regular.Leaf.Pent.Round.lastOnly lin sz small t done⟩

end Erdos19.Profile32Round
