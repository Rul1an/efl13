module
public import EFL13.M33Three.ReciprocalScanX4555013B00
public import EFL13.M33Three.ReciprocalScanX4555013B01
public import EFL13.M33Three.ReciprocalScanX4555013B02
public import EFL13.M33Three.ReciprocalScanX4555013B03
public import EFL13.M33Three.ReciprocalScanX4555013B04
public import EFL13.M33Three.ReciprocalScanX4555013B05
public import EFL13.M33Three.ReciprocalScanX4555013B06
public import EFL13.M33Three.ReciprocalScanX4555013B07
public import EFL13.M33Three.ReciprocalScanX4555013B08
public import EFL13.M33Three.ReciprocalScanX4555013B09
public import EFL13.M33Three.ReciprocalScanX4555013B10
public import EFL13.M33Three.ReciprocalScanX4555013B11
public import EFL13.M33Three.ReciprocalScanX4555013B12
public import EFL13.M33Three.ReciprocalScanX4555013B13
public import EFL13.M33Three.ReciprocalScanX4555013B14
public import EFL13.M33Three.ReciprocalScanX4555013B15
public import EFL13.M33Three.ReciprocalScanX4555013B16
public import EFL13.M33Three.ReciprocalScanX4555013B17
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555013
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 6 block0
  apply Batch.extend r5 6 6 block1
  apply Batch.extend r5 12 6 block2
  apply Batch.extend r5 18 7 block3
  apply Batch.extend r5 25 7 block4
  apply Batch.extend r5 32 7 block5
  apply Batch.extend r5 39 7 block6
  apply Batch.extend r5 46 7 block7
  apply Batch.extend r5 53 7 block8
  apply Batch.extend r5 60 9 block9
  apply Batch.extend r5 69 10 block10
  apply Batch.extend r5 79 10 block11
  apply Batch.extend r5 89 10 block12
  apply Batch.extend r5 99 14 block13
  apply Batch.extend r5 113 15 block14
  apply Batch.extend r5 128 18 block15
  apply Batch.extend r5 146 32 block16
  apply Batch.extend r5 178 42 block17
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555013
