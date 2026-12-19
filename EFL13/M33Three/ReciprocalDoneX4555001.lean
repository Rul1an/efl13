module
public import EFL13.M33Three.ReciprocalScanX4555001B00
public import EFL13.M33Three.ReciprocalScanX4555001B01
public import EFL13.M33Three.ReciprocalScanX4555001B02
public import EFL13.M33Three.ReciprocalScanX4555001B03
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555001
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 20 block0
  apply Batch.extend r5 20 23 block1
  apply Batch.extend r5 43 33 block2
  apply Batch.extend r5 76 65 block3
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555001
