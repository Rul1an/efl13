module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneBox
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows0
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows1
public import EFL13.M33Three.ReciprocalTwoBatchShared1Rows3
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared1
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem runWide : cube votes.length (codes0 ++ codes1) (codes3) = true := by decide +kernel
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared1
