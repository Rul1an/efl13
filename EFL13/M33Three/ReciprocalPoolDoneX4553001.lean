module
public import EFL13.M33Three.ReciprocalProofX4553001B000
public import EFL13.M33Three.ReciprocalProofX4553001B001
public import EFL13.M33Three.ReciprocalProofX4553001B002
public import EFL13.M33Three.ReciprocalProofX4553001B003
public import EFL13.M33Three.ReciprocalProofX4553001B004
public import EFL13.M33Three.ReciprocalProofX4553001B005
public import EFL13.M33Three.ReciprocalProofX4553001B006
public import EFL13.M33Three.ReciprocalProofX4553001B007
public import EFL13.M33Three.ReciprocalProofX4553001B008
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553001
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 6 block0
  apply Batch.triangleExtend r5 6 5 block1
  apply Batch.triangleExtend r5 11 5 block2
  apply Batch.triangleExtend r5 16 4 block3
  apply Batch.triangleExtend r5 20 4 block4
  apply Batch.triangleExtend r5 24 4 block5
  apply Batch.triangleExtend r5 28 4 block6
  apply Batch.triangleExtend r5 32 8 block7
  apply Batch.triangleExtend r5 40 7 block8
  apply Batch.triangleExtend r5 47 6 block9
  apply Batch.triangleExtend r5 53 6 block10
  apply Batch.triangleExtend r5 59 6 block11
  apply Batch.triangleExtend r5 65 12 block12
  apply Batch.triangleExtend r5 77 11 block13
  apply Batch.triangleExtend r5 88 21 block14
  apply Batch.triangleExtend r5 109 32 block15
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553001
