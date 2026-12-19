module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch64 : List ℕ × List (List ℕ) := ([33, 72, 130, 272],[[36, 80, 136, 258], [40, 68, 144, 258], [40, 80, 132, 258], [48, 68, 136, 258]])
theorem half64 : patch64.2.all (fun u => Twin.verify W shorts 1 (patch64.1,u)) = true := by
  decide +kernel
def patch65 : List ℕ × List (List ℕ) := ([33, 72, 132, 272],[[36, 80, 130, 264], [36, 80, 136, 258], [40, 68, 144, 258], [40, 80, 130, 260], [48, 68, 130, 264], [48, 68, 136, 258]])
theorem half65 : patch65.2.all (fun u => Twin.verify W shorts 1 (patch65.1,u)) = true := by
  decide +kernel
def patch66 : List ℕ × List (List ℕ) := ([36, 72, 129, 258],[[40, 68, 130, 272], [40, 80, 130, 260], [48, 68, 130, 264]])
theorem half66 : patch66.2.all (fun u => Twin.verify W shorts 1 (patch66.1,u)) = true := by
  decide +kernel
def patch67 : List ℕ × List (List ℕ) := ([36, 72, 129, 272],[[40, 68, 144, 258], [40, 80, 130, 260], [40, 80, 132, 258], [48, 68, 130, 264], [48, 68, 136, 258]])
theorem half67 : patch67.2.all (fun u => Twin.verify W shorts 1 (patch67.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
