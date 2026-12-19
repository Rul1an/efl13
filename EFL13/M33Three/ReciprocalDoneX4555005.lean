module
public import EFL13.M33Three.ReciprocalScanX4555005B00
public import EFL13.M33Three.ReciprocalScanX4555005B01
public import EFL13.M33Three.ReciprocalScanX4555005B02
public import EFL13.M33Three.ReciprocalScanX4555005B03
public import EFL13.M33Three.ReciprocalScanX4555005B04
public import EFL13.M33Three.ReciprocalScanX4555005B05
public import EFL13.M33Three.ReciprocalScanX4555005B06
public import EFL13.M33Three.ReciprocalScanX4555005B07
public import EFL13.M33Three.ReciprocalScanX4555005B08
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555005
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 10 block0
  apply Batch.extend r5 10 10 block1
  apply Batch.extend r5 20 10 block2
  apply Batch.extend r5 30 10 block3
  apply Batch.extend r5 40 14 block4
  apply Batch.extend r5 54 15 block5
  apply Batch.extend r5 69 19 block6
  apply Batch.extend r5 88 24 block7
  apply Batch.extend r5 112 68 block8
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555005
