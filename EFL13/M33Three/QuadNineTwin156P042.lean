module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch42 : List ℕ × List (List ℕ) := ([10, 48, 129, 320],[[12, 80, 130, 288], [12, 80, 160, 258], [18, 40, 192, 260], [18, 72, 132, 288], [18, 72, 160, 260], [20, 40, 192, 258], [20, 72, 130, 288], [20, 72, 160, 258], [36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264], [36, 80, 136, 258], [40, 68, 130, 272], [40, 68, 144, 258]])
theorem half42 : patch42.2.all (fun u => Twin.verify W shorts 1 (patch42.1,u)) = true := by
  decide +kernel
def patch43 : List ℕ × List (List ℕ) := ([10, 48, 129, 320],[[40, 80, 130, 260], [40, 80, 132, 258]])
theorem half43 : patch43.2.all (fun u => Twin.verify W shorts 1 (patch43.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
