module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch29 : List ℕ × List (List ℕ) := ([20, 33, 66, 384],[[36, 72, 130, 272], [36, 80, 130, 264], [48, 68, 130, 264], [48, 72, 130, 260]])
theorem half29 : patch29.2.all (fun u => Twin.verify W shorts 1 (patch29.1,u)) = true := by
  decide +kernel
def patch30 : List ℕ × List (List ℕ) := ([20, 65, 130, 264],[[36, 66, 136, 272], [36, 72, 144, 258], [36, 80, 136, 258]])
theorem half30 : patch30.2.all (fun u => Twin.verify W shorts 1 (patch30.1,u)) = true := by
  decide +kernel
def patch31 : List ℕ × List (List ℕ) := ([20, 65, 130, 288],[[36, 66, 136, 272], [36, 66, 144, 264], [36, 72, 144, 258], [36, 80, 136, 258], [48, 66, 132, 264], [48, 66, 136, 260], [48, 68, 136, 258], [48, 72, 132, 258]])
theorem half31 : patch31.2.all (fun u => Twin.verify W shorts 1 (patch31.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
