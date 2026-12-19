module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch28 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[12, 48, 130, 320], [12, 48, 192, 258], [12, 80, 130, 288], [12, 80, 160, 258], [18, 40, 132, 320], [18, 40, 192, 260], [18, 68, 136, 288], [18, 68, 160, 264], [18, 72, 132, 288], [18, 72, 160, 260], [20, 40, 130, 320], [20, 40, 192, 258], [20, 72, 130, 288], [20, 72, 160, 258]])
theorem half28 : patch28.2.all (fun u => Twin.verify W shorts 1 (patch28.1,u)) = true := by
  decide +kernel
def patch29 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[40, 68, 144, 258], [40, 80, 130, 260], [40, 80, 132, 258], [48, 68, 130, 264], [48, 68, 136, 258], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half29 : patch29.2.all (fun u => Twin.verify W shorts 1 (patch29.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
