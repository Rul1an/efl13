module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneBox
public import EFL13.M33Three.ReciprocalTwoBatchShared3Rows0
public import EFL13.M33Three.ReciprocalTwoBatchShared3Rows1
public import EFL13.M33Three.ReciprocalTwoBatchShared3Rows2
public import EFL13.M33Three.ReciprocalTwoBatchShared3Rows3
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared3
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem runLow : cube votes.length (codes1 ++ codes2 ++ codes3) (codes0 ++ codes1 ++ codes2) = true := by decide +kernel
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared3
