module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch20 : List ℕ × List (List ℕ) := ([10, 33, 144, 320],[[12, 48, 192, 258], [12, 80, 130, 288], [12, 80, 160, 258], [18, 36, 72, 384], [18, 36, 192, 264], [18, 40, 68, 384], [18, 40, 192, 260], [18, 68, 136, 288], [18, 68, 160, 264], [18, 72, 132, 288], [18, 72, 160, 260], [20, 40, 192, 258], [20, 72, 130, 288], [20, 72, 160, 258]])
theorem half20 : patch20.2.all (fun u => Twin.verify W shorts 1 (patch20.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
