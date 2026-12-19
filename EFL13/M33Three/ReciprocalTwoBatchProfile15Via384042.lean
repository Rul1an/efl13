module
public import EFL13.M33Three.Profile18Census
public import EFL13.M33Three.ReciprocalTwoBatchFlexBoth
public import EFL13.M33Three.ReciprocalTwoBatchThreeProfiles
@[expose] public section
namespace Erdos19.Profile15Via384042
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFL13M33Three.QuadNine.Walk10
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem oldRows : Profile18.pending = Selective.prior := by
  rw [Profile18.pending,Profile19.exactRows]
  decide +kernel

def Needed := TwoCut.Cases Selective.otherRows additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧
      QuadNine.Bounded Q ∧ Profile18Census.Residual Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile18Census.graph
  intro Q sz lin cov cap mem a b c d e f
  rw [oldRows] at mem
  by_cases here : TwoCut.row Q ∈ Selective.threeRows
  · exact Selective.threeClosed mixPanels lin sz cap here
  exact remaining Q sz lin cov cap (List.mem_filter.mpr ⟨mem,decide_eq_true here⟩) a b c d e f
end Erdos19.Profile15Via384042
