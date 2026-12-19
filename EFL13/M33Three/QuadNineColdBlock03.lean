module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell3 : grid shortRows ([10, 20, 96, 384],[34, 72, 132, 272]) = true := by decide +kernel
theorem cell4 : grid shortRows ([10, 20, 96, 384],[34, 80, 132, 264]) = true := by decide +kernel
theorem cell5 : grid shortRows ([10, 36, 80, 384],[12, 18, 160, 320]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
