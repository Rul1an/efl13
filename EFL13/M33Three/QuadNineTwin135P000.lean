module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch0 : List ℕ × List (List ℕ) := ([12, 18, 33, 192],[[20, 66, 136, 288], [20, 66, 160, 264], [36, 66, 136, 272], [36, 66, 144, 264], [36, 72, 144, 258]])
theorem half0 : patch0.2.all (fun u => Twin.verify W shorts 1 (patch0.1,u)) = true := by
  decide +kernel
def patch1 : List ℕ × List (List ℕ) := ([12, 18, 65, 160],[[20, 66, 136, 288], [20, 96, 130, 264], [36, 66, 136, 272], [36, 66, 144, 264], [36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264], [36, 80, 136, 258]])
theorem half1 : patch1.2.all (fun u => Twin.verify W shorts 1 (patch1.1,u)) = true := by
  decide +kernel
def patch2 : List ℕ × List (List ℕ) := ([12, 18, 65, 384],[[20, 66, 136, 288], [20, 96, 130, 264], [36, 66, 136, 272], [36, 72, 130, 272], [36, 80, 130, 264]])
theorem half2 : patch2.2.all (fun u => Twin.verify W shorts 1 (patch2.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
