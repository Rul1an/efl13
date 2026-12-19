module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch46 : List ℕ × List (List ℕ) := ([10, 48, 132, 320],[[20, 40, 65, 130], [20, 40, 65, 258], [20, 40, 65, 384], [20, 40, 129, 258], [20, 40, 130, 257], [20, 40, 192, 257], [20, 40, 192, 258], [20, 65, 130, 264], [20, 65, 130, 288], [20, 65, 136, 258], [20, 65, 136, 288], [20, 65, 160, 258], [20, 65, 160, 264], [20, 72, 129, 258]])
theorem half46 : patch46.2.all (fun u => Twin.verify W shorts 1 (patch46.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
