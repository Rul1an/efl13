module
public import EFL13.M33Three.ReciprocalProofX6443000B000
public import EFL13.M33Three.ReciprocalProofX6443000B001
public import EFL13.M33Three.ReciprocalProofX6443000B002
public import EFL13.M33Three.ReciprocalProofX6443000B003
public import EFL13.M33Three.ReciprocalProofX6443000B004
public import EFL13.M33Three.ReciprocalProofX6443000B005
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6443000
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 4 4 3 := by
  apply Pool.via painted
  rw [index4, index3]
  change Cover (r4.drop 0) (r4.drop 0) r3
  apply Batch.triangleExtend r4 0 8 block0
  apply Batch.triangleExtend r4 8 9 block1
  apply Batch.triangleExtend r4 17 10 block2
  apply Batch.triangleExtend r4 27 10 block3
  apply Batch.triangleExtend r4 37 12 block4
  apply Batch.triangleExtend r4 49 13 block5
  apply Batch.triangleExtend r4 62 14 block6
  apply Batch.triangleExtend r4 76 17 block7
  apply Batch.triangleExtend r4 93 20 block8
  apply Batch.triangleExtend r4 113 67 block9
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6443000
