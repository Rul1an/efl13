module
public import EFL13.M33Three.ReciprocalProofX4553013B000
public import EFL13.M33Three.ReciprocalProofX4553013B001
public import EFL13.M33Three.ReciprocalProofX4553013B002
public import EFL13.M33Three.ReciprocalProofX4553013B003
public import EFL13.M33Three.ReciprocalProofX4553013B004
public import EFL13.M33Three.ReciprocalProofX4553013B005
public import EFL13.M33Three.ReciprocalProofX4553013B006
public import EFL13.M33Three.ReciprocalProofX4553013B007
public import EFL13.M33Three.ReciprocalProofX4553013B008
public import EFL13.M33Three.ReciprocalProofX4553013B009
public import EFL13.M33Three.ReciprocalProofX4553013B010
public import EFL13.M33Three.ReciprocalProofX4553013B011
public import EFL13.M33Three.ReciprocalProofX4553013B012
public import EFL13.M33Three.ReciprocalProofX4553013B013
public import EFL13.M33Three.ReciprocalProofX4553013B014
public import EFL13.M33Three.ReciprocalProofX4553013B015
public import EFL13.M33Three.ReciprocalProofX4553013B016
public import EFL13.M33Three.ReciprocalProofX4553013B017
public import EFL13.M33Three.ReciprocalProofX4553013B018
public import EFL13.M33Three.ReciprocalProofX4553013B019
public import EFL13.M33Three.ReciprocalProofX4553013B020
public import EFL13.M33Three.ReciprocalProofX4553013B021
public import EFL13.M33Three.ReciprocalProofX4553013B022
public import EFL13.M33Three.ReciprocalProofX4553013B023
public import EFL13.M33Three.ReciprocalProofX4553013B024
public import EFL13.M33Three.ReciprocalProofX4553013B025
public import EFL13.M33Three.ReciprocalProofX4553013B026
public import EFL13.M33Three.ReciprocalProofX4553013B027
public import EFL13.M33Three.ReciprocalProofX4553013B028
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553013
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
  apply Batch.triangleExtend r5 42 2 block21
  apply Batch.triangleExtend r5 44 2 block22
  apply Batch.triangleExtend r5 46 2 block23
  apply Batch.triangleExtend r5 48 2 block24
  apply Batch.triangleExtend r5 50 2 block25
  apply Batch.triangleExtend r5 52 2 block26
  apply Batch.triangleExtend r5 54 2 block27
  apply Batch.triangleExtend r5 56 2 block28
  apply Batch.triangleExtend r5 58 2 block29
  apply Batch.triangleExtend r5 60 3 block30
  apply Batch.triangleExtend r5 63 3 block31
  apply Batch.triangleExtend r5 66 3 block32
  apply Batch.triangleExtend r5 69 3 block33
  apply Batch.triangleExtend r5 72 3 block34
  apply Batch.triangleExtend r5 75 3 block35
  apply Batch.triangleExtend r5 78 3 block36
  apply Batch.triangleExtend r5 81 3 block37
  apply Batch.triangleExtend r5 84 3 block38
  apply Batch.triangleExtend r5 87 3 block39
  apply Batch.triangleExtend r5 90 3 block40
  apply Batch.triangleExtend r5 93 3 block41
  apply Batch.triangleExtend r5 96 3 block42
  apply Batch.triangleExtend r5 99 4 block43
  apply Batch.triangleExtend r5 103 4 block44
  apply Batch.triangleExtend r5 107 4 block45
  apply Batch.triangleExtend r5 111 5 block46
  apply Batch.triangleExtend r5 116 5 block47
  apply Batch.triangleExtend r5 121 5 block48
  apply Batch.triangleExtend r5 126 5 block49
  apply Batch.triangleExtend r5 131 5 block50
  apply Batch.triangleExtend r5 136 6 block51
  apply Batch.triangleExtend r5 142 10 block52
  apply Batch.triangleExtend r5 152 11 block53
  apply Batch.triangleExtend r5 163 11 block54
  apply Batch.triangleExtend r5 174 46 block55
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553013
