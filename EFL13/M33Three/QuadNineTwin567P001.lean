module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch1 : List ℕ × List (List ℕ) := ([10, 33, 68, 144],[[12, 34, 80, 384], [12, 48, 66, 384], [12, 48, 130, 320], [12, 80, 130, 288], [20, 34, 72, 384], [20, 34, 136, 320], [20, 66, 136, 288], [20, 72, 130, 288], [34, 72, 132, 272], [34, 80, 132, 264], [34, 80, 136, 260], [36, 66, 136, 272], [36, 72, 130, 272], [36, 80, 130, 264]])
theorem half1 : patch1.2.all (fun u => Twin.verify W shorts 1 (patch1.1,u)) = true := by
  decide +kernel
def patch2 : List ℕ × List (List ℕ) := ([10, 33, 68, 144],[[36, 80, 136, 258]])
theorem half2 : patch2.2.all (fun u => Twin.verify W shorts 1 (patch2.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
