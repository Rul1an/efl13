module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch33 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[12, 65, 130, 288], [12, 65, 160, 258], [12, 65, 160, 272], [12, 80, 129, 258], [12, 80, 129, 288], [12, 80, 130, 257], [12, 80, 130, 288], [12, 80, 160, 257], [12, 80, 160, 258], [18, 40, 129, 260], [18, 40, 132, 257], [18, 40, 192, 257], [18, 40, 192, 260], [18, 68, 136, 288]])
theorem half33 : patch33.2.all (fun u => Twin.verify W shorts 1 (patch33.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
