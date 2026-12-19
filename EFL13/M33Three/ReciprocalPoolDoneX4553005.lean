module
public import EFL13.M33Three.ReciprocalProofX4553005B000
public import EFL13.M33Three.ReciprocalProofX4553005B001
public import EFL13.M33Three.ReciprocalProofX4553005B002
public import EFL13.M33Three.ReciprocalProofX4553005B003
public import EFL13.M33Three.ReciprocalProofX4553005B004
public import EFL13.M33Three.ReciprocalProofX4553005B005
public import EFL13.M33Three.ReciprocalProofX4553005B006
public import EFL13.M33Three.ReciprocalProofX4553005B007
public import EFL13.M33Three.ReciprocalProofX4553005B008
public import EFL13.M33Three.ReciprocalProofX4553005B009
public import EFL13.M33Three.ReciprocalProofX4553005B010
public import EFL13.M33Three.ReciprocalProofX4553005B011
public import EFL13.M33Three.ReciprocalProofX4553005B012
public import EFL13.M33Three.ReciprocalProofX4553005B013
public import EFL13.M33Three.ReciprocalProofX4553005B014
public import EFL13.M33Three.ReciprocalProofX4553005B015
public import EFL13.M33Three.ReciprocalProofX4553005B016
public import EFL13.M33Three.ReciprocalProofX4553005B017
public import EFL13.M33Three.ReciprocalProofX4553005B018
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553005
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 3 block0
  apply Batch.triangleExtend r5 3 3 block1
  apply Batch.triangleExtend r5 6 3 block2
  apply Batch.triangleExtend r5 9 3 block3
  apply Batch.triangleExtend r5 12 3 block4
  apply Batch.triangleExtend r5 15 3 block5
  apply Batch.triangleExtend r5 18 3 block6
  apply Batch.triangleExtend r5 21 3 block7
  apply Batch.triangleExtend r5 24 3 block8
  apply Batch.triangleExtend r5 27 3 block9
  apply Batch.triangleExtend r5 30 3 block10
  apply Batch.triangleExtend r5 33 3 block11
  apply Batch.triangleExtend r5 36 3 block12
  apply Batch.triangleExtend r5 39 3 block13
  apply Batch.triangleExtend r5 42 4 block14
  apply Batch.triangleExtend r5 46 4 block15
  apply Batch.triangleExtend r5 50 4 block16
  apply Batch.triangleExtend r5 54 4 block17
  apply Batch.triangleExtend r5 58 4 block18
  apply Batch.triangleExtend r5 62 4 block19
  apply Batch.triangleExtend r5 66 4 block20
  apply Batch.triangleExtend r5 70 4 block21
  apply Batch.triangleExtend r5 74 4 block22
  apply Batch.triangleExtend r5 78 7 block23
  apply Batch.triangleExtend r5 85 7 block24
  apply Batch.triangleExtend r5 92 7 block25
  apply Batch.triangleExtend r5 99 6 block26
  apply Batch.triangleExtend r5 105 6 block27
  apply Batch.triangleExtend r5 111 11 block28
  apply Batch.triangleExtend r5 122 16 block29
  apply Batch.triangleExtend r5 138 42 block30
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553005
