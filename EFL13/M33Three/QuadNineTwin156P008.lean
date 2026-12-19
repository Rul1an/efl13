module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch8 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[33, 72, 132, 272], [33, 72, 144, 258], [33, 72, 144, 260], [33, 80, 130, 260], [33, 80, 130, 264], [33, 80, 132, 258], [33, 80, 132, 264], [33, 80, 136, 258], [33, 80, 136, 260], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 130, 257], [36, 72, 130, 272], [36, 72, 144, 257]])
theorem half8 : patch8.2.all (fun u => Twin.verify W shorts 1 (patch8.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
