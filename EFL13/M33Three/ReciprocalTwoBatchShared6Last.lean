module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneCut
public import EFL13.M33Three.ReciprocalTwoBatchShared6Rows4
public import EFL13.M33Three.ReciprocalTwoBatchShared6Rows3
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared6
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem runMain : box votes.length (cutX codes4) codes3 codes0 = true := by decide +kernel
theorem runSide : box votes.length [stamp votes FourRoute.Last.special] (cutY codes3) codes0 = true :=
  by decide +kernel
theorem provedLast : FourRoute.Table fits head [4] [3] [0] :=
  sliced (V:=votes) headGood list4 list3 list0 runMain runSide
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared6
