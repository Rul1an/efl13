module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch55 : List ℕ × List (List ℕ) := ([12, 33, 144, 320],[[20, 40, 192, 258], [20, 72, 130, 288], [20, 72, 160, 258], [36, 72, 130, 272], [36, 80, 130, 264], [36, 80, 136, 258], [40, 68, 130, 272], [40, 80, 130, 260], [40, 80, 132, 258], [48, 68, 130, 264], [48, 68, 136, 258], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half55 : patch55.2.all (fun u => Twin.verify W shorts 1 (patch55.1,u)) = true := by
  decide +kernel
def patch56 : List ℕ × List (List ℕ) := ([12, 48, 129, 258],[[20, 40, 130, 320], [20, 72, 130, 288], [36, 72, 130, 272], [36, 80, 130, 264], [40, 68, 130, 272], [40, 80, 130, 260]])
theorem half56 : patch56.2.all (fun u => Twin.verify W shorts 1 (patch56.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
