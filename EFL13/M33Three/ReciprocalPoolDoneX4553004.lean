module
public import EFL13.M33Three.ReciprocalProofX4553004B000
public import EFL13.M33Three.ReciprocalProofX4553004B001
public import EFL13.M33Three.ReciprocalProofX4553004B002
public import EFL13.M33Three.ReciprocalProofX4553004B003
public import EFL13.M33Three.ReciprocalProofX4553004B004
public import EFL13.M33Three.ReciprocalProofX4553004B005
public import EFL13.M33Three.ReciprocalProofX4553004B006
public import EFL13.M33Three.ReciprocalProofX4553004B007
public import EFL13.M33Three.ReciprocalProofX4553004B008
public import EFL13.M33Three.ReciprocalProofX4553004B009
public import EFL13.M33Three.ReciprocalProofX4553004B010
public import EFL13.M33Three.ReciprocalProofX4553004B011
public import EFL13.M33Three.ReciprocalProofX4553004B012
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553004
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 3 block0
  apply Batch.triangleExtend r5 3 3 block1
  apply Batch.triangleExtend r5 6 4 block2
  apply Batch.triangleExtend r5 10 3 block3
  apply Batch.triangleExtend r5 13 3 block4
  apply Batch.triangleExtend r5 16 4 block5
  apply Batch.triangleExtend r5 20 3 block6
  apply Batch.triangleExtend r5 23 3 block7
  apply Batch.triangleExtend r5 26 3 block8
  apply Batch.triangleExtend r5 29 3 block9
  apply Batch.triangleExtend r5 32 3 block10
  apply Batch.triangleExtend r5 35 4 block11
  apply Batch.triangleExtend r5 39 5 block12
  apply Batch.triangleExtend r5 44 5 block13
  apply Batch.triangleExtend r5 49 5 block14
  apply Batch.triangleExtend r5 54 5 block15
  apply Batch.triangleExtend r5 59 5 block16
  apply Batch.triangleExtend r5 64 5 block17
  apply Batch.triangleExtend r5 69 6 block18
  apply Batch.triangleExtend r5 75 8 block19
  apply Batch.triangleExtend r5 83 9 block20
  apply Batch.triangleExtend r5 92 8 block21
  apply Batch.triangleExtend r5 100 10 block22
  apply Batch.triangleExtend r5 110 19 block23
  apply Batch.triangleExtend r5 129 35 block24
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553004
