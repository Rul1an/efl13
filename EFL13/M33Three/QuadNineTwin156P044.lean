module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch44 : List ℕ × List (List ℕ) := ([10, 48, 132, 320],[[12, 33, 80, 130], [12, 33, 80, 258], [12, 33, 80, 384], [12, 33, 130, 272], [12, 33, 144, 258], [12, 33, 192, 258], [12, 33, 192, 272], [12, 65, 130, 272], [12, 65, 130, 288], [12, 65, 144, 258], [12, 65, 144, 288], [12, 65, 160, 258], [12, 65, 160, 272], [12, 80, 129, 258]])
theorem half44 : patch44.2.all (fun u => Twin.verify W shorts 1 (patch44.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
