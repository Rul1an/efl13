module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell15 : grid shortRows ([10, 36, 80, 384],[40, 66, 132, 272]) = true := by decide +kernel
theorem cell16 : grid shortRows ([10, 36, 80, 384],[40, 68, 130, 272]) = true := by decide +kernel
theorem cell17 : grid shortRows ([10, 36, 80, 384],[48, 68, 130, 264]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
