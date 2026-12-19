module
public import EFL13.M33Three.ReciprocalProofX4553002B000
public import EFL13.M33Three.ReciprocalProofX4553002B001
public import EFL13.M33Three.ReciprocalProofX4553002B002
public import EFL13.M33Three.ReciprocalProofX4553002B003
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553002
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 9 block0
  apply Batch.triangleExtend r5 9 9 block1
  apply Batch.triangleExtend r5 18 8 block2
  apply Batch.triangleExtend r5 26 11 block3
  apply Batch.triangleExtend r5 37 17 block4
  apply Batch.triangleExtend r5 54 42 block5
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553002
