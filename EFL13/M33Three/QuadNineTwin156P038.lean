module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch38 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[40, 80, 129, 260], [40, 80, 130, 257], [40, 80, 130, 260], [40, 80, 132, 257], [40, 80, 132, 258], [48, 65, 130, 260], [48, 65, 130, 264], [48, 65, 132, 258], [48, 65, 132, 264], [48, 65, 136, 258], [48, 65, 136, 260], [48, 68, 129, 258], [48, 68, 129, 264], [48, 68, 130, 257]])
theorem half38 : patch38.2.all (fun u => Twin.verify W shorts 1 (patch38.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
