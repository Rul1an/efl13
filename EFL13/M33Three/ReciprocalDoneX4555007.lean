module
public import EFL13.M33Three.ReciprocalScanX4555007B00
public import EFL13.M33Three.ReciprocalScanX4555007B01
public import EFL13.M33Three.ReciprocalScanX4555007B02
public import EFL13.M33Three.ReciprocalScanX4555007B03
public import EFL13.M33Three.ReciprocalScanX4555007B04
public import EFL13.M33Three.ReciprocalScanX4555007B05
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555007
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 16 block0
  apply Batch.extend r5 16 16 block1
  apply Batch.extend r5 32 16 block2
  apply Batch.extend r5 48 25 block3
  apply Batch.extend r5 73 41 block4
  apply Batch.extend r5 114 42 block5
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555007
