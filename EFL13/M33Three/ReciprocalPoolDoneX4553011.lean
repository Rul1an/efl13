module
public import EFL13.M33Three.ReciprocalProofX4553011B000
public import EFL13.M33Three.ReciprocalProofX4553011B001
public import EFL13.M33Three.ReciprocalProofX4553011B002
public import EFL13.M33Three.ReciprocalProofX4553011B003
public import EFL13.M33Three.ReciprocalProofX4553011B004
public import EFL13.M33Three.ReciprocalProofX4553011B005
public import EFL13.M33Three.ReciprocalProofX4553011B006
public import EFL13.M33Three.ReciprocalProofX4553011B007
public import EFL13.M33Three.ReciprocalProofX4553011B008
public import EFL13.M33Three.ReciprocalProofX4553011B009
public import EFL13.M33Three.ReciprocalProofX4553011B010
public import EFL13.M33Three.ReciprocalProofX4553011B011
public import EFL13.M33Three.ReciprocalProofX4553011B012
public import EFL13.M33Three.ReciprocalProofX4553011B013
public import EFL13.M33Three.ReciprocalProofX4553011B014
public import EFL13.M33Three.ReciprocalProofX4553011B015
public import EFL13.M33Three.ReciprocalProofX4553011B016
public import EFL13.M33Three.ReciprocalProofX4553011B017
public import EFL13.M33Three.ReciprocalProofX4553011B018
public import EFL13.M33Three.ReciprocalProofX4553011B019
public import EFL13.M33Three.ReciprocalProofX4553011B020
public import EFL13.M33Three.ReciprocalProofX4553011B021
public import EFL13.M33Three.ReciprocalProofX4553011B022
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553011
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
  apply Batch.triangleExtend r5 12 2 block4
  apply Batch.triangleExtend r5 14 2 block5
  apply Batch.triangleExtend r5 16 2 block6
  apply Batch.triangleExtend r5 18 2 block7
  apply Batch.triangleExtend r5 20 2 block8
  apply Batch.triangleExtend r5 22 2 block9
  apply Batch.triangleExtend r5 24 2 block10
  apply Batch.triangleExtend r5 26 2 block11
  apply Batch.triangleExtend r5 28 2 block12
  apply Batch.triangleExtend r5 30 2 block13
  apply Batch.triangleExtend r5 32 2 block14
  apply Batch.triangleExtend r5 34 2 block15
  apply Batch.triangleExtend r5 36 2 block16
  apply Batch.triangleExtend r5 38 3 block17
  apply Batch.triangleExtend r5 41 4 block18
  apply Batch.triangleExtend r5 45 4 block19
  apply Batch.triangleExtend r5 49 4 block20
  apply Batch.triangleExtend r5 53 3 block21
  apply Batch.triangleExtend r5 56 3 block22
  apply Batch.triangleExtend r5 59 3 block23
  apply Batch.triangleExtend r5 62 3 block24
  apply Batch.triangleExtend r5 65 3 block25
  apply Batch.triangleExtend r5 68 3 block26
  apply Batch.triangleExtend r5 71 3 block27
  apply Batch.triangleExtend r5 74 3 block28
  apply Batch.triangleExtend r5 77 4 block29
  apply Batch.triangleExtend r5 81 6 block30
  apply Batch.triangleExtend r5 87 6 block31
  apply Batch.triangleExtend r5 93 6 block32
  apply Batch.triangleExtend r5 99 6 block33
  apply Batch.triangleExtend r5 105 6 block34
  apply Batch.triangleExtend r5 111 6 block35
  apply Batch.triangleExtend r5 117 10 block36
  apply Batch.triangleExtend r5 127 14 block37
  apply Batch.triangleExtend r5 141 14 block38
  apply Batch.triangleExtend r5 155 37 block39
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553011
