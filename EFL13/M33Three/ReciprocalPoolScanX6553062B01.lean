module
public import EFL13.M33Three.ReciprocalPoolR5X6553062
public import EFL13.M33Three.ReciprocalPoolR3X6553062
public import EFL13.M33Three.ReciprocalScan
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553062
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem block1 : Batch.scan 10 10 r3 20 (r5.drop 12) = true := by decide +kernel
end EFL13M33Three.QuadNine.Walk10.X6553062
