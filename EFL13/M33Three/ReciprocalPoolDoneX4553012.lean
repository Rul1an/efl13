module
public import EFL13.M33Three.ReciprocalProofX4553012B000
public import EFL13.M33Three.ReciprocalProofX4553012B001
public import EFL13.M33Three.ReciprocalProofX4553012B002
public import EFL13.M33Three.ReciprocalProofX4553012B003
public import EFL13.M33Three.ReciprocalProofX4553012B004
public import EFL13.M33Three.ReciprocalProofX4553012B005
public import EFL13.M33Three.ReciprocalProofX4553012B006
public import EFL13.M33Three.ReciprocalProofX4553012B007
public import EFL13.M33Three.ReciprocalProofX4553012B008
public import EFL13.M33Three.ReciprocalProofX4553012B009
public import EFL13.M33Three.ReciprocalProofX4553012B010
public import EFL13.M33Three.ReciprocalProofX4553012B011
public import EFL13.M33Three.ReciprocalProofX4553012B012
public import EFL13.M33Three.ReciprocalProofX4553012B013
public import EFL13.M33Three.ReciprocalProofX4553012B014
public import EFL13.M33Three.ReciprocalProofX4553012B015
public import EFL13.M33Three.ReciprocalProofX4553012B016
public import EFL13.M33Three.ReciprocalProofX4553012B017
public import EFL13.M33Three.ReciprocalProofX4553012B018
public import EFL13.M33Three.ReciprocalProofX4553012B019
public import EFL13.M33Three.ReciprocalProofX4553012B020
public import EFL13.M33Three.ReciprocalProofX4553012B021
public import EFL13.M33Three.ReciprocalProofX4553012B022
public import EFL13.M33Three.ReciprocalProofX4553012B023
public import EFL13.M33Three.ReciprocalProofX4553012B024
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553012
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5, index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.triangleExtend r5 0 2 block0
  apply Batch.triangleExtend r5 2 2 block1
  apply Batch.triangleExtend r5 4 2 block2
  apply Batch.triangleExtend r5 6 2 block3
  apply Batch.triangleExtend r5 8 2 block4
  apply Batch.triangleExtend r5 10 2 block5
  apply Batch.triangleExtend r5 12 2 block6
  apply Batch.triangleExtend r5 14 2 block7
  apply Batch.triangleExtend r5 16 2 block8
  apply Batch.triangleExtend r5 18 2 block9
  apply Batch.triangleExtend r5 20 2 block10
  apply Batch.triangleExtend r5 22 2 block11
  apply Batch.triangleExtend r5 24 2 block12
  apply Batch.triangleExtend r5 26 2 block13
  apply Batch.triangleExtend r5 28 2 block14
  apply Batch.triangleExtend r5 30 2 block15
  apply Batch.triangleExtend r5 32 2 block16
  apply Batch.triangleExtend r5 34 2 block17
  apply Batch.triangleExtend r5 36 2 block18
  apply Batch.triangleExtend r5 38 2 block19
  apply Batch.triangleExtend r5 40 2 block20
  apply Batch.triangleExtend r5 42 3 block21
  apply Batch.triangleExtend r5 45 3 block22
  apply Batch.triangleExtend r5 48 3 block23
  apply Batch.triangleExtend r5 51 3 block24
  apply Batch.triangleExtend r5 54 3 block25
  apply Batch.triangleExtend r5 57 3 block26
  apply Batch.triangleExtend r5 60 3 block27
  apply Batch.triangleExtend r5 63 3 block28
  apply Batch.triangleExtend r5 66 3 block29
  apply Batch.triangleExtend r5 69 3 block30
  apply Batch.triangleExtend r5 72 3 block31
  apply Batch.triangleExtend r5 75 3 block32
  apply Batch.triangleExtend r5 78 3 block33
  apply Batch.triangleExtend r5 81 3 block34
  apply Batch.triangleExtend r5 84 5 block35
  apply Batch.triangleExtend r5 89 5 block36
  apply Batch.triangleExtend r5 94 5 block37
  apply Batch.triangleExtend r5 99 5 block38
  apply Batch.triangleExtend r5 104 5 block39
  apply Batch.triangleExtend r5 109 5 block40
  apply Batch.triangleExtend r5 114 5 block41
  apply Batch.triangleExtend r5 119 5 block42
  apply Batch.triangleExtend r5 124 11 block43
  apply Batch.triangleExtend r5 135 11 block44
  apply Batch.triangleExtend r5 146 10 block45
  apply Batch.triangleExtend r5 156 48 block46
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553012
