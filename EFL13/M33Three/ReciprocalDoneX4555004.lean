module
public import EFL13.M33Three.ReciprocalScanX4555004B00
public import EFL13.M33Three.ReciprocalScanX4555004B01
public import EFL13.M33Three.ReciprocalScanX4555004B02
public import EFL13.M33Three.ReciprocalScanX4555004B03
public import EFL13.M33Three.ReciprocalScanX4555004B04
public import EFL13.M33Three.ReciprocalScanX4555004B05
public import EFL13.M33Three.ReciprocalScanX4555004B06
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555004
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 13 block0
  apply Batch.extend r5 13 13 block1
  apply Batch.extend r5 26 14 block2
  apply Batch.extend r5 40 19 block3
  apply Batch.extend r5 59 23 block4
  apply Batch.extend r5 82 40 block5
  apply Batch.extend r5 122 42 block6
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555004
