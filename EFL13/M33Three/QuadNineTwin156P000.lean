module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch0 : List ℕ × List (List ℕ) := ([10, 20, 33, 192],[[12, 18, 160, 320], [12, 48, 130, 320], [12, 80, 130, 288], [12, 80, 160, 258], [18, 36, 72, 384], [18, 36, 136, 320], [18, 40, 68, 384], [18, 40, 132, 320], [18, 68, 136, 288], [18, 68, 160, 264], [18, 72, 132, 288], [18, 72, 160, 260], [36, 72, 130, 272], [36, 72, 144, 258]])
theorem half0 : patch0.2.all (fun u => Twin.verify W shorts 1 (patch0.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
