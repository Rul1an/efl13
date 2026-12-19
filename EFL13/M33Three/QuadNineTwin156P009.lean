module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch9 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[36, 72, 144, 258], [36, 80, 129, 258], [36, 80, 129, 264], [36, 80, 130, 257], [36, 80, 130, 264], [36, 80, 136, 257], [36, 80, 136, 258], [40, 80, 129, 258], [40, 80, 129, 260], [40, 80, 130, 257], [40, 80, 130, 260], [40, 80, 132, 257], [40, 80, 132, 258]])
theorem half9 : patch9.2.all (fun u => Twin.verify W shorts 1 (patch9.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
