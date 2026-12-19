module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch37 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[33, 80, 130, 264], [33, 80, 132, 258], [33, 80, 132, 264], [33, 80, 136, 258], [33, 80, 136, 260], [40, 65, 130, 260], [40, 65, 130, 272], [40, 65, 132, 258], [40, 65, 132, 272], [40, 68, 129, 258], [40, 68, 129, 272], [40, 68, 130, 257], [40, 68, 130, 272], [40, 80, 129, 258]])
theorem half37 : patch37.2.all (fun u => Twin.verify W shorts 1 (patch37.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
