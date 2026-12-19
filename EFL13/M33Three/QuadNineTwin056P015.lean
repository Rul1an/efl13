module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch15 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[40, 68, 144, 258], [48, 66, 132, 264], [48, 66, 136, 257], [48, 66, 136, 260], [48, 68, 130, 264], [48, 68, 136, 258]])
theorem half15 : patch15.2.all (fun u => Twin.verify W shorts 2 (patch15.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
