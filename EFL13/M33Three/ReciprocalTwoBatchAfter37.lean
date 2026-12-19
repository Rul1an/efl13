module
public import EFL13.M33Three.ReciprocalTwoBatchProfile15Via384042
public import EFL13.M33Three.Profile17
public import EFL13.M33Three.ReciprocalTwoBatchBridge37
public import EFL13.M33Three.ReciprocalTwoBatchOddEven
public import EFL13.M33Three.ReciprocalTwoBatchBankRoute
@[expose] public section
namespace Erdos19.ViaFirstOdd
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFL13M33Three.QuadNine.Walk10
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open EFL13M33Three.QuadNine
def Remaining (rows : List Selective.Row) := TwoCut.Cases rows additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧
      QuadNine.Bounded Q ∧ Profile18Census.Residual Q)

theorem graph37 (remaining : Remaining rest37) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile15Via384042.graph
  intro Q sz lin cov cap mem a b c d e f
  rw [Erdos19.ViaFirstOdd.split.1,List.mem_cons] at mem
  rcases mem with m|m
  · exact at37 QuadNine.sixMassReady QuadNine.pairCover sz lin cov cap m
  exact remaining Q sz lin cov cap m a b c d e f

theorem graphTarget (fortyFour : Last44) (panels : SixSwapPanels)
    (banks : SharedBanks) (short : ShortCross) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply graph37
  intro Q sz lin cov cap mem _ _ _ _ _ _
  exact after37 fortyFour panels (bankRoute banks short) sz lin cov cap mem
end Erdos19.ViaFirstOdd
