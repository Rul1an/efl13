module
public import EFL13.M33Three.ReciprocalProofX4553008B000
public import EFL13.M33Three.ReciprocalProofX4553008B001
public import EFL13.M33Three.ReciprocalProofX4553008B002
public import EFL13.M33Three.ReciprocalProofX4553008B003
public import EFL13.M33Three.ReciprocalProofX4553008B004
public import EFL13.M33Three.ReciprocalProofX4553008B005
public import EFL13.M33Three.ReciprocalProofX4553008B006
public import EFL13.M33Three.ReciprocalProofX4553008B007
public import EFL13.M33Three.ReciprocalProofX4553008B008
public import EFL13.M33Three.ReciprocalProofX4553008B009
public import EFL13.M33Three.ReciprocalProofX4553008B010
public import EFL13.M33Three.ReciprocalProofX4553008B011
public import EFL13.M33Three.ReciprocalProofX4553008B012
public import EFL13.M33Three.ReciprocalProofX4553008B013
public import EFL13.M33Three.ReciprocalProofX4553008B014
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553008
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
  apply Batch.triangleExtend r5 42 3 block14
  apply Batch.triangleExtend r5 45 3 block15
  apply Batch.triangleExtend r5 48 3 block16
  apply Batch.triangleExtend r5 51 3 block17
  apply Batch.triangleExtend r5 54 3 block18
  apply Batch.triangleExtend r5 57 3 block19
  apply Batch.triangleExtend r5 60 6 block20
  apply Batch.triangleExtend r5 66 6 block21
  apply Batch.triangleExtend r5 72 6 block22
  apply Batch.triangleExtend r5 78 6 block23
  apply Batch.triangleExtend r5 84 6 block24
  apply Batch.triangleExtend r5 90 6 block25
  apply Batch.triangleExtend r5 96 6 block26
  apply Batch.triangleExtend r5 102 6 block27
  apply Batch.triangleExtend r5 108 6 block28
  apply Batch.triangleExtend r5 114 66 block29
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553008
