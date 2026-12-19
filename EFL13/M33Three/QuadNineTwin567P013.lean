module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch13 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[34, 72, 129, 260], [34, 72, 132, 257], [34, 72, 132, 272], [40, 66, 129, 260], [40, 66, 132, 257], [40, 66, 132, 272], [40, 68, 129, 258], [40, 68, 129, 272], [40, 68, 130, 257], [40, 68, 130, 272], [40, 68, 144, 257], [40, 68, 144, 258], [48, 68, 129, 258], [48, 68, 130, 257]])
theorem half13 : patch13.2.all (fun u => Twin.verify W shorts 1 (patch13.1,u)) = true := by
  decide +kernel
def patch14 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[48, 68, 130, 264]])
theorem half14 : patch14.2.all (fun u => Twin.verify W shorts 1 (patch14.1,u)) = true := by
  decide +kernel
def patch15 : List ℕ × List (List ℕ) := ([33, 66, 132, 264],[[34, 68, 136, 272], [34, 72, 144, 260], [34, 80, 136, 260], [40, 68, 130, 272], [40, 68, 144, 258], [48, 68, 136, 258]])
theorem half15 : patch15.2.all (fun u => Twin.verify W shorts 1 (patch15.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
