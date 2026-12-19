module
public import EFL13.M33Three.ReciprocalProofX4553007B000
public import EFL13.M33Three.ReciprocalProofX4553007B001
public import EFL13.M33Three.ReciprocalProofX4553007B002
public import EFL13.M33Three.ReciprocalProofX4553007B003
public import EFL13.M33Three.ReciprocalProofX4553007B004
public import EFL13.M33Three.ReciprocalProofX4553007B005
public import EFL13.M33Three.ReciprocalProofX4553007B006
public import EFL13.M33Three.ReciprocalProofX4553007B007
public import EFL13.M33Three.ReciprocalProofX4553007B008
public import EFL13.M33Three.ReciprocalProofX4553007B009
public import EFL13.M33Three.ReciprocalProofX4553007B010
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 4 block0
  apply Batch.triangleExtend r5 4 4 block1
  apply Batch.triangleExtend r5 8 4 block2
  apply Batch.triangleExtend r5 12 4 block3
  apply Batch.triangleExtend r5 16 4 block4
  apply Batch.triangleExtend r5 20 4 block5
  apply Batch.triangleExtend r5 24 4 block6
  apply Batch.triangleExtend r5 28 4 block7
  apply Batch.triangleExtend r5 32 4 block8
  apply Batch.triangleExtend r5 36 4 block9
  apply Batch.triangleExtend r5 40 4 block10
  apply Batch.triangleExtend r5 44 4 block11
  apply Batch.triangleExtend r5 48 4 block12
  apply Batch.triangleExtend r5 52 4 block13
  apply Batch.triangleExtend r5 56 7 block14
  apply Batch.triangleExtend r5 63 11 block15
  apply Batch.triangleExtend r5 74 11 block16
  apply Batch.triangleExtend r5 85 11 block17
  apply Batch.triangleExtend r5 96 11 block18
  apply Batch.triangleExtend r5 107 49 block19
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553007
