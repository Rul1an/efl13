module
public import EFL13.M33Three.ReciprocalScanX4555008B00
public import EFL13.M33Three.ReciprocalScanX4555008B01
public import EFL13.M33Three.ReciprocalScanX4555008B02
public import EFL13.M33Three.ReciprocalScanX4555008B03
public import EFL13.M33Three.ReciprocalScanX4555008B04
public import EFL13.M33Three.ReciprocalScanX4555008B05
public import EFL13.M33Three.ReciprocalScanX4555008B06
public import EFL13.M33Three.ReciprocalScanX4555008B07
public import EFL13.M33Three.ReciprocalScanX4555008B08
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555008
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 11 block0
  apply Batch.extend r5 11 11 block1
  apply Batch.extend r5 22 11 block2
  apply Batch.extend r5 33 11 block3
  apply Batch.extend r5 44 11 block4
  apply Batch.extend r5 55 17 block5
  apply Batch.extend r5 72 23 block6
  apply Batch.extend r5 95 23 block7
  apply Batch.extend r5 118 62 block8
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555008
