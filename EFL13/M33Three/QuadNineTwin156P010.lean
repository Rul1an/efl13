module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch10 : List ℕ × List (List ℕ) := ([10, 33, 68, 144],[[12, 48, 130, 320], [12, 48, 192, 258], [12, 80, 130, 288], [12, 80, 160, 258], [18, 36, 72, 384], [18, 36, 136, 320], [18, 36, 192, 264], [18, 40, 132, 320], [18, 40, 192, 260], [18, 72, 132, 288], [18, 72, 160, 260], [20, 40, 130, 320], [20, 40, 192, 258], [20, 72, 130, 288]])
theorem half10 : patch10.2.all (fun u => Twin.verify W shorts 1 (patch10.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
