module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch36 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[20, 72, 129, 288], [20, 72, 130, 257], [20, 72, 130, 288], [20, 72, 160, 257], [20, 72, 160, 258], [33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 136, 258], [33, 68, 136, 272], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 258], [33, 72, 132, 272], [33, 80, 130, 260]])
theorem half36 : patch36.2.all (fun u => Twin.verify W shorts 1 (patch36.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
