module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell12 : grid shortRows ([10, 36, 80, 384],[20, 96, 130, 264]) = true := by decide +kernel
theorem cell13 : grid shortRows ([10, 36, 80, 384],[34, 68, 136, 272]) = true := by decide +kernel
theorem cell14 : grid shortRows ([10, 36, 80, 384],[34, 72, 132, 272]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
