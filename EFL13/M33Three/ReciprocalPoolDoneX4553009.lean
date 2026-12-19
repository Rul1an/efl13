module
public import EFL13.M33Three.ReciprocalProofX4553009B000
public import EFL13.M33Three.ReciprocalProofX4553009B001
public import EFL13.M33Three.ReciprocalProofX4553009B002
public import EFL13.M33Three.ReciprocalProofX4553009B003
public import EFL13.M33Three.ReciprocalProofX4553009B004
public import EFL13.M33Three.ReciprocalProofX4553009B005
public import EFL13.M33Three.ReciprocalProofX4553009B006
public import EFL13.M33Three.ReciprocalProofX4553009B007
public import EFL13.M33Three.ReciprocalProofX4553009B008
public import EFL13.M33Three.ReciprocalProofX4553009B009
public import EFL13.M33Three.ReciprocalProofX4553009B010
public import EFL13.M33Three.ReciprocalProofX4553009B011
public import EFL13.M33Three.ReciprocalProofX4553009B012
public import EFL13.M33Three.ReciprocalProofX4553009B013
public import EFL13.M33Three.ReciprocalProofX4553009B014
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4553009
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
  apply Batch.triangleExtend r5 16 3 block4
  apply Batch.triangleExtend r5 19 3 block5
  apply Batch.triangleExtend r5 22 3 block6
  apply Batch.triangleExtend r5 25 3 block7
  apply Batch.triangleExtend r5 28 3 block8
  apply Batch.triangleExtend r5 31 3 block9
  apply Batch.triangleExtend r5 34 3 block10
  apply Batch.triangleExtend r5 37 3 block11
  apply Batch.triangleExtend r5 40 3 block12
  apply Batch.triangleExtend r5 43 3 block13
  apply Batch.triangleExtend r5 46 3 block14
  apply Batch.triangleExtend r5 49 3 block15
  apply Batch.triangleExtend r5 52 3 block16
  apply Batch.triangleExtend r5 55 4 block17
  apply Batch.triangleExtend r5 59 7 block18
  apply Batch.triangleExtend r5 66 6 block19
  apply Batch.triangleExtend r5 72 5 block20
  apply Batch.triangleExtend r5 77 5 block21
  apply Batch.triangleExtend r5 82 5 block22
  apply Batch.triangleExtend r5 87 6 block23
  apply Batch.triangleExtend r5 93 12 block24
  apply Batch.triangleExtend r5 105 10 block25
  apply Batch.triangleExtend r5 115 10 block26
  apply Batch.triangleExtend r5 125 23 block27
  apply Batch.triangleExtend r5 148 25 block28
  exact Batch.triangleLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4553009
