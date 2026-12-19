module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch32 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[12, 33, 80, 130], [12, 33, 80, 258], [12, 33, 80, 384], [12, 33, 130, 272], [12, 33, 192, 258], [12, 33, 192, 272], [12, 48, 65, 130], [12, 48, 65, 258], [12, 48, 65, 384], [12, 48, 129, 258], [12, 48, 130, 257], [12, 48, 192, 257], [12, 48, 192, 258], [12, 65, 130, 272]])
theorem half32 : patch32.2.all (fun u => Twin.verify W shorts 1 (patch32.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
