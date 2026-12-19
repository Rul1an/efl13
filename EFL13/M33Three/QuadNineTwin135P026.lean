module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch26 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[48, 65, 132, 258], [48, 65, 132, 264], [48, 65, 136, 258], [48, 65, 136, 260], [48, 68, 129, 258], [48, 68, 129, 264], [48, 68, 130, 257], [48, 68, 130, 264], [48, 68, 136, 257], [48, 68, 136, 258], [48, 72, 129, 258], [48, 72, 129, 260], [48, 72, 130, 257], [48, 72, 130, 260]])
theorem half26 : patch26.2.all (fun u => Twin.verify W shorts 1 (patch26.1,u)) = true := by
  decide +kernel
def patch27 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[48, 72, 132, 257], [48, 72, 132, 258]])
theorem half27 : patch27.2.all (fun u => Twin.verify W shorts 1 (patch27.1,u)) = true := by
  decide +kernel
def patch28 : List ℕ × List (List ℕ) := ([20, 33, 66, 136],[[36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264]])
theorem half28 : patch28.2.all (fun u => Twin.verify W shorts 1 (patch28.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
