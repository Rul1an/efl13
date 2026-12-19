module
public import EFL13.M33Three.ReciprocalProofX4553003B000
public import EFL13.M33Three.ReciprocalProofX4553003B001
public import EFL13.M33Three.ReciprocalProofX4553003B002
public import EFL13.M33Three.ReciprocalProofX4553003B003
public import EFL13.M33Three.ReciprocalProofX4553003B004
public import EFL13.M33Three.ReciprocalProofX4553003B005
public import EFL13.M33Three.ReciprocalProofX4553003B006
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553003
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 6 block0
  apply Batch.triangleExtend r5 6 6 block1
  apply Batch.triangleExtend r5 12 6 block2
  apply Batch.triangleExtend r5 18 6 block3
  apply Batch.triangleExtend r5 24 6 block4
  apply Batch.triangleExtend r5 30 6 block5
  apply Batch.triangleExtend r5 36 6 block6
  apply Batch.triangleExtend r5 42 6 block7
  apply Batch.triangleExtend r5 48 6 block8
  apply Batch.triangleExtend r5 54 12 block9
  apply Batch.triangleExtend r5 66 14 block10
  apply Batch.triangleExtend r5 80 48 block11
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553003
