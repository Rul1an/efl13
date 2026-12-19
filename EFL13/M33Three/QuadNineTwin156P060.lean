module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch60 : List ℕ × List (List ℕ) := ([12, 48, 130, 320],[[40, 65, 144, 258], [40, 65, 144, 260], [40, 68, 129, 258], [40, 68, 129, 272], [40, 68, 144, 257], [40, 68, 144, 258], [40, 80, 129, 258], [40, 80, 129, 260], [40, 80, 132, 257], [40, 80, 132, 258]])
theorem half60 : patch60.2.all (fun u => Twin.verify W shorts 1 (patch60.1,u)) = true := by
  decide +kernel
def patch61 : List ℕ × List (List ℕ) := ([33, 68, 130, 264],[[36, 72, 144, 258], [36, 80, 136, 258], [40, 80, 132, 258], [48, 72, 132, 258]])
theorem half61 : patch61.2.all (fun u => Twin.verify W shorts 1 (patch61.1,u)) = true := by
  decide +kernel
def patch62 : List ℕ × List (List ℕ) := ([33, 68, 136, 272],[[36, 72, 144, 258], [40, 80, 130, 260], [40, 80, 132, 258]])
theorem half62 : patch62.2.all (fun u => Twin.verify W shorts 1 (patch62.1,u)) = true := by
  decide +kernel
def patch63 : List ℕ × List (List ℕ) := ([33, 72, 130, 260],[[36, 80, 136, 258], [40, 68, 144, 258], [40, 80, 132, 258], [48, 68, 136, 258]])
theorem half63 : patch63.2.all (fun u => Twin.verify W shorts 1 (patch63.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
