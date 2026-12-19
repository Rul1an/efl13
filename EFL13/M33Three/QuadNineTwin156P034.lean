module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch34 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[18, 68, 160, 264], [18, 72, 129, 260], [18, 72, 129, 288], [18, 72, 132, 257], [18, 72, 132, 288], [18, 72, 160, 257], [18, 72, 160, 260], [20, 33, 72, 130], [20, 33, 72, 258], [20, 33, 72, 384], [20, 33, 130, 264], [20, 33, 136, 258], [20, 33, 192, 258], [20, 33, 192, 264]])
theorem half34 : patch34.2.all (fun u => Twin.verify W shorts 1 (patch34.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
