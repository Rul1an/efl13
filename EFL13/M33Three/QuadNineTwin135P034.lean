module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch34 : List ℕ × List (List ℕ) := ([33, 66, 132, 264],[[36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 136, 258], [48, 68, 136, 258], [48, 72, 130, 260]])
theorem half34 : patch34.2.all (fun u => Twin.verify W shorts 1 (patch34.1,u)) = true := by
  decide +kernel
def patch35 : List ℕ × List (List ℕ) := ([33, 66, 132, 272],[[36, 72, 144, 258], [36, 80, 130, 264], [36, 80, 136, 258], [48, 68, 130, 264], [48, 68, 136, 258], [48, 72, 130, 260]])
theorem half35 : patch35.2.all (fun u => Twin.verify W shorts 1 (patch35.1,u)) = true := by
  decide +kernel
def patch36 : List ℕ × List (List ℕ) := ([36, 65, 130, 264],[[48, 66, 136, 260], [48, 68, 136, 258], [48, 72, 132, 258]])
theorem half36 : patch36.2.all (fun u => Twin.verify W shorts 1 (patch36.1,u)) = true := by
  decide +kernel
def patch37 : List ℕ × List (List ℕ) := ([36, 65, 130, 272],[[48, 66, 132, 264], [48, 66, 136, 260], [48, 68, 136, 258], [48, 72, 132, 258]])
theorem half37 : patch37.2.all (fun u => Twin.verify W shorts 1 (patch37.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
