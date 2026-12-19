module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch17 : List ℕ × List (List ℕ) := ([10, 33, 132, 272],[[20, 72, 130, 288], [20, 72, 160, 258], [36, 72, 144, 258], [36, 80, 130, 264], [36, 80, 136, 258], [40, 68, 144, 258], [40, 80, 130, 260], [48, 68, 130, 264], [48, 68, 136, 258], [48, 72, 130, 260]])
theorem half17 : patch17.2.all (fun u => Twin.verify W shorts 1 (patch17.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
