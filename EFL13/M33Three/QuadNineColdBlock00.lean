module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell0 : grid shortRows ([10, 20, 96, 384],[12, 18, 160, 320]) = true := by decide +kernel
theorem cell1 : grid shortRows ([10, 20, 96, 384],[12, 34, 144, 320]) = true := by decide +kernel
theorem cell2 : grid shortRows ([10, 20, 96, 384],[34, 68, 136, 272]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
