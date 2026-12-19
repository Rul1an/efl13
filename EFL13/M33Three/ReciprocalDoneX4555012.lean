module
public import EFL13.M33Three.ReciprocalScanX4555012B00
public import EFL13.M33Three.ReciprocalScanX4555012B01
public import EFL13.M33Three.ReciprocalScanX4555012B02
public import EFL13.M33Three.ReciprocalScanX4555012B03
public import EFL13.M33Three.ReciprocalScanX4555012B04
public import EFL13.M33Three.ReciprocalScanX4555012B05
public import EFL13.M33Three.ReciprocalScanX4555012B06
public import EFL13.M33Three.ReciprocalScanX4555012B07
public import EFL13.M33Three.ReciprocalScanX4555012B08
public import EFL13.M33Three.ReciprocalScanX4555012B09
public import EFL13.M33Three.ReciprocalScanX4555012B10
public import EFL13.M33Three.ReciprocalScanX4555012B11
public import EFL13.M33Three.ReciprocalScanX4555012B12
public import EFL13.M33Three.ReciprocalScanX4555012B13
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555012
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 7 block0
  apply Batch.extend r5 7 7 block1
  apply Batch.extend r5 14 7 block2
  apply Batch.extend r5 21 7 block3
  apply Batch.extend r5 28 7 block4
  apply Batch.extend r5 35 8 block5
  apply Batch.extend r5 43 10 block6
  apply Batch.extend r5 53 10 block7
  apply Batch.extend r5 63 10 block8
  apply Batch.extend r5 73 10 block9
  apply Batch.extend r5 83 16 block10
  apply Batch.extend r5 99 16 block11
  apply Batch.extend r5 115 24 block12
  apply Batch.extend r5 139 65 block13
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555012
