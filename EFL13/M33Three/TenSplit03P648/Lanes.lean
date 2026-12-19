module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenSplit03P648.Rows

@[expose] public section
namespace EFL13M33Three.TenSplit03P648
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 10 matrix strips i=true := by
  change Fin 110 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863687823888,#[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 25, 24, 26, 27, 29, 28, 30, 32, 31, 33, 35, 34, 36, 38, 37, 40, 39, 41, 43, 42, 44, 46, 45, 47, 49, 48, 50, 52, 51, 53, 55, 54, 56, 57, 59, 58, 60, 62, 61, 63, 65, 64, 66, 68, 67, 69, 71, 70, 72, 74, 73, 75, 77, 76, 78, 80, 79, 81, 83, 82, 84, 86, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 7, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 20, 22, 21, 23, 24, 26, 25, 28, 27, 29, 31, 30, 32, 34, 33, 35, 37, 36, 38, 39, 41, 40, 42, 44, 43, 45, 47, 46, 48, 50, 49, 51, 53, 52, 54, 56, 55, 58, 57, 59, 61, 60, 62, 64, 63, 65, 67, 66, 68, 70, 69, 71, 73, 72, 74, 76, 75, 77, 79, 78, 80, 82, 81, 83, 85, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
end EFL13M33Three.TenSplit03P648
