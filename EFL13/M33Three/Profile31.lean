module
public import EFL13.M33Three.Profile32Round
public import EFL13.M33Three.LeafCrossStep
@[expose] public section

namespace Erdos19.Profile31
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def pending := Profile32.pending.filter Cross.keep31

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem exactRows : pending = Cross.residual := by
  have eq : Profile32.pending = Cross.prior := by decide +kernel
  rw [pending,eq,Cross.exact31.1]

def Needed := TwoCut.Cases pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile32Round.graph
  intro Q sz lin cov cap mem a b c d e f
  rcases Cross.drop56 sz lin cap (rs := Profile32.pending) mem with done | kept
  · exact done
  exact remaining Q sz lin cov cap kept a b c d e ⟨f.1,f.2.1,f.2.2.1⟩

end Erdos19.Profile31
