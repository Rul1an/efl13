module
public import EFL13.M33Three.Profile31
public import EFL13.M33Three.CrossDozenStep
@[expose] public section

namespace Erdos19.Profile30
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def pending := Profile31.pending.filter Cross.Doz.keep30
theorem exactRows : pending = Cross.Doz.residual := by
  rw [pending,Profile31.exactRows]
  exact Cross.Doz.exact30.1

def Needed := TwoCut.Cases pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile31.graph
  intro Q sz lin cov cap mem a b c d e f
  rcases Cross.Doz.drop54 sz lin cap (rs := Profile31.pending) mem with done | kept
  · exact done
  exact remaining Q sz lin cov cap kept a b c d e f

end Erdos19.Profile30
