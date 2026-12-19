module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch24 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[12, 33, 130, 272], [12, 33, 130, 320], [12, 33, 144, 320], [12, 48, 65, 130], [12, 48, 129, 258], [12, 48, 129, 320], [12, 48, 130, 320], [12, 65, 130, 272], [12, 65, 130, 288], [12, 65, 144, 288], [18, 40, 129, 260], [18, 40, 129, 320], [18, 40, 132, 320], [18, 68, 129, 264]])
theorem half24 : patch24.2.all (fun u => Twin.verify W shorts 1 (patch24.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
