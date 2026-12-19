module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch18 : List ℕ × List (List ℕ) := ([12, 65, 130, 288],[[18, 68, 160, 264], [18, 72, 160, 260], [18, 96, 132, 264], [18, 96, 136, 260], [20, 66, 160, 264], [20, 72, 160, 258], [20, 96, 136, 258], [36, 66, 136, 272], [36, 66, 144, 264], [36, 72, 144, 258], [36, 80, 136, 258], [48, 66, 132, 264], [48, 66, 136, 260], [48, 68, 136, 258]])
theorem half18 : patch18.2.all (fun u => Twin.verify W shorts 1 (patch18.1,u)) = true := by
  decide +kernel
def patch19 : List ℕ × List (List ℕ) := ([12, 65, 130, 288],[[48, 72, 132, 258]])
theorem half19 : patch19.2.all (fun u => Twin.verify W shorts 1 (patch19.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
