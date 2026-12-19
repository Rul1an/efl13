module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenSplit01P328.Rows

@[expose] public section
namespace EFL13M33Three.TenSplit01P328
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 10 matrix strips i=true := by
  change Fin 109 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3021967314924033,#[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 48, 49, 51, 50, 53, 52, 54, 55, 57, 56, 59, 58, 61, 60, 63, 62, 65, 64, 67, 66, 69, 68, 70, 71, 73, 72, 75, 74, 77, 76, 79, 78, 81, 80, 83, 82, 84, 85, 86, 87, 89, 88, 91, 90, 93, 92, 95, 94, 97, 96, 99, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108]⟩,
⟨3582863702569488,#[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21, 26, 27, 24, 25, 30, 31, 28, 29, 34, 35, 32, 33, 38, 39, 36, 37, 42, 43, 40, 41, 46, 47, 44, 45, 49, 48, 50, 51, 52, 53, 55, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 84, 87, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
end EFL13M33Three.TenSplit01P328
