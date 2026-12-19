module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch26 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[20, 65, 130, 288], [20, 65, 136, 288], [20, 72, 129, 258], [20, 72, 129, 288], [20, 72, 130, 288], [33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 136, 272], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 272], [40, 65, 130, 260], [40, 65, 130, 272], [40, 65, 132, 272]])
theorem half26 : patch26.2.all (fun u => Twin.verify W shorts 1 (patch26.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
