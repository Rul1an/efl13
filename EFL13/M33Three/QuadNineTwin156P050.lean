module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch50 : List ℕ × List (List ℕ) := ([10, 48, 132, 320],[[40, 68, 129, 272], [40, 68, 130, 257], [40, 68, 130, 272], [40, 68, 144, 257], [40, 68, 144, 258], [40, 80, 129, 258], [40, 80, 129, 260], [40, 80, 130, 257], [40, 80, 130, 260]])
theorem half50 : patch50.2.all (fun u => Twin.verify W shorts 1 (patch50.1,u)) = true := by
  decide +kernel
def patch51 : List ℕ × List (List ℕ) := ([12, 33, 80, 130],[[20, 40, 192, 258], [20, 72, 160, 258], [36, 72, 144, 258], [40, 68, 144, 258], [48, 68, 136, 258], [48, 72, 132, 258]])
theorem half51 : patch51.2.all (fun u => Twin.verify W shorts 1 (patch51.1,u)) = true := by
  decide +kernel
def patch52 : List ℕ × List (List ℕ) := ([12, 33, 80, 384],[[20, 40, 130, 320], [20, 72, 130, 288], [36, 72, 130, 272], [40, 68, 130, 272], [48, 68, 130, 264], [48, 72, 130, 260]])
theorem half52 : patch52.2.all (fun u => Twin.verify W shorts 1 (patch52.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
