module
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11Test0
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11Test1
public import EFL13.M33Three.ReciprocalTwoBatchJoint3H11Test2
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H11
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem test : Traces (voters.length+1) xs ys := by
  have rest := combineTraces test1 test2
  rw [List.take_append_drop] at rest
  have result := combineTraces test0 rest
  rw [List.take_append_drop] at result
  exact result
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree.H11
