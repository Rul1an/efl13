module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch25 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[18, 68, 129, 288], [18, 68, 136, 288], [18, 72, 129, 260], [18, 72, 129, 288], [18, 72, 132, 288], [20, 33, 72, 130], [20, 33, 130, 264], [20, 33, 130, 320], [20, 33, 136, 320], [20, 40, 65, 130], [20, 40, 129, 258], [20, 40, 129, 320], [20, 40, 130, 320], [20, 65, 130, 264]])
theorem half25 : patch25.2.all (fun u => Twin.verify W shorts 1 (patch25.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
