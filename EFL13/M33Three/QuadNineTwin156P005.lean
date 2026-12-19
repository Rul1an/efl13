module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch5 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[12, 18, 192, 288], [12, 33, 80, 130], [12, 33, 80, 258], [12, 33, 80, 384], [12, 33, 130, 272], [12, 33, 144, 258], [12, 33, 192, 258], [12, 33, 192, 272], [12, 48, 129, 258], [12, 48, 130, 257], [12, 48, 192, 257], [12, 48, 192, 258], [18, 33, 68, 136], [18, 33, 68, 264]])
theorem half5 : patch5.2.all (fun u => Twin.verify W shorts 1 (patch5.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
