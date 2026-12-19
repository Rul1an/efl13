module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch11 : List ℕ × List (List ℕ) := ([10, 33, 68, 144],[[20, 72, 160, 258], [36, 72, 130, 272], [36, 80, 130, 264], [36, 80, 136, 258], [40, 80, 130, 260], [40, 80, 132, 258], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half11 : patch11.2.all (fun u => Twin.verify W shorts 1 (patch11.1,u)) = true := by
  decide +kernel
def patch12 : List ℕ × List (List ℕ) := ([10, 33, 68, 384],[[12, 48, 130, 320], [12, 80, 130, 288], [18, 36, 136, 320], [18, 40, 132, 320], [18, 72, 132, 288], [20, 40, 130, 320], [20, 72, 130, 288], [36, 72, 130, 272], [36, 80, 130, 264], [40, 80, 130, 260], [48, 72, 130, 260]])
theorem half12 : patch12.2.all (fun u => Twin.verify W shorts 1 (patch12.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
