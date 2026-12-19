module
public import EFL13.M33Three.ReciprocalProofX5444000B000
public import EFL13.M33Three.ReciprocalProofX5444000B001
public import EFL13.M33Three.ReciprocalProofX5444000B002
public import EFL13.M33Three.ReciprocalProofX5444000B003
public import EFL13.M33Three.ReciprocalProofX5444000B004
public import EFL13.M33Three.ReciprocalProofX5444000B005
public import EFL13.M33Three.ReciprocalProofX5444000B006
public import EFL13.M33Three.ReciprocalProofX5444000B007
public import EFL13.M33Three.ReciprocalProofX5444000B008
public import EFL13.M33Three.ReciprocalProofX5444000B009
public import EFL13.M33Three.ReciprocalProofX5444000B010
public import EFL13.M33Three.ReciprocalProofX5444000B011
public import EFL13.M33Three.ReciprocalProofX5444000B012
public import EFL13.M33Three.ReciprocalProofX5444000B013
public import EFL13.M33Three.ReciprocalProofX5444000B014
public import EFL13.M33Three.ReciprocalProofX5444000B015
public import EFL13.M33Three.ReciprocalProofX5444000B016
public import EFL13.M33Three.ReciprocalProofX5444000B017
public import EFL13.M33Three.ReciprocalProofX5444000B018
public import EFL13.M33Three.ReciprocalProofX5444000B019
public import EFL13.M33Three.ReciprocalProofX5444000B020
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X5444000
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 4 4 4 := by
  apply Pool.via painted
  rw [index4]
  change Cover r4 (r4.drop 0) (r4.drop 0)
  apply Batch.median r4 0 14 block0
  apply Batch.median r4 14 14 block1
  apply Batch.median r4 28 14 block2
  apply Batch.median r4 42 14 block3
  apply Batch.median r4 56 14 block4
  apply Batch.median r4 70 14 block5
  apply Batch.median r4 84 14 block6
  apply Batch.median r4 98 14 block7
  apply Batch.median r4 112 13 block8
  apply Batch.median r4 125 11 block9
  apply Batch.median r4 136 11 block10
  apply Batch.median r4 147 10 block11
  apply Batch.median r4 157 10 block12
  apply Batch.median r4 167 9 block13
  apply Batch.median r4 176 9 block14
  apply Batch.median r4 185 9 block15
  apply Batch.median r4 194 9 block16
  apply Batch.median r4 203 9 block17
  apply Batch.median r4 212 9 block18
  apply Batch.median r4 221 8 block19
  apply Batch.median r4 229 10 block20
  apply Batch.median r4 239 11 block21
  apply Batch.median r4 250 10 block22
  apply Batch.median r4 260 11 block23
  apply Batch.median r4 271 11 block24
  apply Batch.median r4 282 11 block25
  apply Batch.median r4 293 10 block26
  apply Batch.median r4 303 9 block27
  apply Batch.median r4 312 8 block28
  apply Batch.median r4 320 8 block29
  apply Batch.median r4 328 11 block30
  apply Batch.median r4 339 12 block31
  apply Batch.median r4 351 11 block32
  apply Batch.median r4 362 12 block33
  apply Batch.median r4 374 13 block34
  apply Batch.median r4 387 13 block35
  apply Batch.median r4 400 13 block36
  apply Batch.median r4 413 14 block37
  apply Batch.median r4 427 14 block38
  apply Batch.median r4 441 14 block39
  apply Batch.median r4 455 14 block40
  apply Batch.median r4 469 14 block41
  apply Batch.median r4 483 12 block42
  exact Batch.medianLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X5444000
