module
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11X
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11Y
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11Product
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H11
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem covered : FirstRows 3 [row] := by
  apply singleThree (r:=row) (V:=voters) (e:=20) (by decide +kernel) headGood
  rw [maskX,maskY]
  exact inflate trimX trimY test
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H11
