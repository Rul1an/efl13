module
public import EFL13.M33Three.ReciprocalScanX4555011B00
public import EFL13.M33Three.ReciprocalScanX4555011B01
public import EFL13.M33Three.ReciprocalScanX4555011B02
public import EFL13.M33Three.ReciprocalScanX4555011B03
public import EFL13.M33Three.ReciprocalScanX4555011B04
public import EFL13.M33Three.ReciprocalScanX4555011B05
public import EFL13.M33Three.ReciprocalScanX4555011B06
public import EFL13.M33Three.ReciprocalScanX4555011B07
public import EFL13.M33Three.ReciprocalScanX4555011B08
public import EFL13.M33Three.ReciprocalScanX4555011B09
public import EFL13.M33Three.ReciprocalScanX4555011B10
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555011
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 9 block0
  apply Batch.extend r5 9 9 block1
  apply Batch.extend r5 18 9 block2
  apply Batch.extend r5 27 9 block3
  apply Batch.extend r5 36 11 block4
  apply Batch.extend r5 47 12 block5
  apply Batch.extend r5 59 12 block6
  apply Batch.extend r5 71 14 block7
  apply Batch.extend r5 85 20 block8
  apply Batch.extend r5 105 26 block9
  apply Batch.extend r5 131 61 block10
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555011
