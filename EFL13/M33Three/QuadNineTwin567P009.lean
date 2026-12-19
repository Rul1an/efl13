module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch9 : List ℕ × List (List ℕ) := ([10, 36, 80, 257],[[12, 34, 144, 320], [12, 48, 66, 384], [12, 48, 130, 320], [12, 66, 144, 288], [20, 34, 72, 384], [20, 34, 136, 320], [20, 40, 66, 384], [20, 40, 130, 320], [34, 68, 136, 272], [34, 68, 144, 264], [34, 72, 132, 272], [40, 66, 132, 272], [40, 68, 130, 272], [40, 68, 144, 258]])
theorem half9 : patch9.2.all (fun u => Twin.verify W shorts 1 (patch9.1,u)) = true := by
  decide +kernel
def patch10 : List ℕ × List (List ℕ) := ([10, 36, 80, 257],[[48, 68, 130, 264]])
theorem half10 : patch10.2.all (fun u => Twin.verify W shorts 1 (patch10.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
