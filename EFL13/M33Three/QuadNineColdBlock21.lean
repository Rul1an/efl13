module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell21 : grid shortRows ([34, 68, 136, 272],[10, 36, 80, 384]) = true := by decide +kernel
theorem cell22 : grid shortRows ([34, 68, 136, 272],[10, 36, 144, 320]) = true := by decide +kernel
theorem cell23 : grid shortRows ([34, 68, 136, 272],[10, 48, 132, 320]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
