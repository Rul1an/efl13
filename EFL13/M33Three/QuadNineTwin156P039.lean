module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch39 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[48, 68, 130, 264], [48, 68, 136, 257], [48, 68, 136, 258], [48, 72, 129, 258], [48, 72, 129, 260], [48, 72, 130, 257], [48, 72, 130, 260], [48, 72, 132, 257], [48, 72, 132, 258]])
theorem half39 : patch39.2.all (fun u => Twin.verify W shorts 1 (patch39.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
