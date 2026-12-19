module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneBox
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows0
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows1
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows2
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows4
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared1
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem runHigh : box votes.length (codes4) (codes0 ++ codes1 ++ codes2) (codes0 ++ codes1) = true := by decide +kernel
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared1
