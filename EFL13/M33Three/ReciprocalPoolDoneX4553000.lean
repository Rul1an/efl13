module
public import EFL13.M33Three.ReciprocalProofX4553000B000
public import EFL13.M33Three.ReciprocalProofX4553000B001
public import EFL13.M33Three.ReciprocalProofX4553000B002
public import EFL13.M33Three.ReciprocalProofX4553000B003
public import EFL13.M33Three.ReciprocalProofX4553000B004
public import EFL13.M33Three.ReciprocalProofX4553000B005
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553000
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 14 block0
  apply Batch.triangleExtend r5 14 8 block1
  apply Batch.triangleExtend r5 22 8 block2
  apply Batch.triangleExtend r5 30 8 block3
  apply Batch.triangleExtend r5 38 8 block4
  apply Batch.triangleExtend r5 46 13 block5
  apply Batch.triangleExtend r5 59 52 block6
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553000
