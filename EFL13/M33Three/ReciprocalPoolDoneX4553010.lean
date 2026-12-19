module
public import EFL13.M33Three.ReciprocalProofX4553010B000
public import EFL13.M33Three.ReciprocalProofX4553010B001
public import EFL13.M33Three.ReciprocalProofX4553010B002
public import EFL13.M33Three.ReciprocalProofX4553010B003
public import EFL13.M33Three.ReciprocalProofX4553010B004
public import EFL13.M33Three.ReciprocalProofX4553010B005
public import EFL13.M33Three.ReciprocalProofX4553010B006
public import EFL13.M33Three.ReciprocalProofX4553010B007
public import EFL13.M33Three.ReciprocalProofX4553010B008
public import EFL13.M33Three.ReciprocalProofX4553010B009
public import EFL13.M33Three.ReciprocalProofX4553010B010
public import EFL13.M33Three.ReciprocalProofX4553010B011
public import EFL13.M33Three.ReciprocalProofX4553010B012
public import EFL13.M33Three.ReciprocalProofX4553010B013
public import EFL13.M33Three.ReciprocalProofX4553010B014
public import EFL13.M33Three.ReciprocalProofX4553010B015
public import EFL13.M33Three.ReciprocalProofX4553010B016
public import EFL13.M33Three.ReciprocalProofX4553010B017
public import EFL13.M33Three.ReciprocalProofX4553010B018
public import EFL13.M33Three.ReciprocalProofX4553010B019
public import EFL13.M33Three.ReciprocalProofX4553010B020
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553010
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
  apply Batch.triangleExtend r5 39 4 block13
  apply Batch.triangleExtend r5 43 4 block14
  apply Batch.triangleExtend r5 47 4 block15
  apply Batch.triangleExtend r5 51 4 block16
  apply Batch.triangleExtend r5 55 4 block17
  apply Batch.triangleExtend r5 59 4 block18
  apply Batch.triangleExtend r5 63 4 block19
  apply Batch.triangleExtend r5 67 4 block20
  apply Batch.triangleExtend r5 71 4 block21
  apply Batch.triangleExtend r5 75 6 block22
  apply Batch.triangleExtend r5 81 7 block23
  apply Batch.triangleExtend r5 88 7 block24
  apply Batch.triangleExtend r5 95 6 block25
  apply Batch.triangleExtend r5 101 6 block26
  apply Batch.triangleExtend r5 107 6 block27
  apply Batch.triangleExtend r5 113 15 block28
  apply Batch.triangleExtend r5 128 16 block29
  apply Batch.triangleExtend r5 144 36 block30
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553010
