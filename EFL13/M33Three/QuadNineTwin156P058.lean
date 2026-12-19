module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch58 : List ℕ × List (List ℕ) := ([12, 48, 130, 320],[[20, 40, 192, 258], [20, 72, 160, 258], [33, 68, 136, 258], [33, 68, 136, 272], [33, 68, 144, 258], [33, 68, 144, 264], [33, 72, 132, 258], [33, 72, 132, 272], [33, 72, 144, 258], [33, 72, 144, 260], [33, 80, 132, 258], [33, 80, 132, 264], [33, 80, 136, 258], [33, 80, 136, 260]])
theorem half58 : patch58.2.all (fun u => Twin.verify W shorts 1 (patch58.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
