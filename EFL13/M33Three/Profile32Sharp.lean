module
public import EFL13.M33Three.Profile32
public import EFL13.M33Three.LeafSharpCut
@[expose] public section

namespace Erdos19.Profile32Sharp
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def Short (Q : Family) :=
  (∀ L ∈ Q, L.card ≤ 3) → 11 ≤ count Q 3 → count Q 3 ≤ 12 → Regular.Leaf.Sharp.Outstanding Q

def Needed := TwoCut.Cases Profile32.pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Short Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile32.graph
  intro Q sz lin cov cap mem a b c d e f
  by_cases done : Colorable Q
  · exact done
  exact remaining Q sz lin cov cap mem a b c d e
    ⟨f.1,f.2,fun small lo hi => Regular.Leaf.Sharp.cut lin lo hi sz small done⟩

end Erdos19.Profile32Sharp
