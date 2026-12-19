module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch15 : List ℕ × List (List ℕ) := ([10, 33, 80, 384],[[12, 48, 130, 320], [18, 36, 136, 320], [18, 40, 132, 320], [18, 68, 136, 288], [18, 72, 132, 288], [20, 40, 130, 320], [20, 72, 130, 288], [36, 72, 130, 272], [40, 68, 130, 272], [48, 68, 130, 264], [48, 72, 130, 260]])
theorem half15 : patch15.2.all (fun u => Twin.verify W shorts 1 (patch15.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
