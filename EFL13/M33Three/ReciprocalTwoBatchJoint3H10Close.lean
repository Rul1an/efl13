module
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H10X
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H10Y
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H10Product
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H10
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem covered : FirstRows 3 [row] := by
  apply singleThree (r:=row) (V:=voters) (e:=20) (by decide +kernel) headGood
  rw [maskX,maskY]
  exact inflate trimX trimY test
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H10
