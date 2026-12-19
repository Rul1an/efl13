module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenSplit01P76.Rows

@[expose] public section
namespace EFL13M33Three.TenSplit01P76
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 9 matrix strips i=true := by
  change Fin 97 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582799279043088,#[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 28, 31, 30, 33, 32, 35, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 44, 47, 46, 49, 48, 51, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 66, 69, 68, 71, 70, 73, 72, 75, 74, 77, 76, 79, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96]⟩,
⟨3582863702569488,#[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 21, 20, 23, 22, 25, 24, 27, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 36, 39, 38, 41, 40, 43, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62, 65, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
end EFL13M33Three.TenSplit01P76
