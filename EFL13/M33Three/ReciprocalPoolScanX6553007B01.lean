module
public import EFL13.M33Three.ReciprocalPoolR5X6553007
public import EFL13.M33Three.ReciprocalPoolR3X6553007
public import EFL13.M33Three.ReciprocalScan
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem block1 : Batch.scan 10 10 r3 12 (r5.drop 33) = true := by decide +kernel
end EFL13M33Three.QuadNine.Walk10.X6553007
