module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R50
def plans : List QuadPlan := []
theorem done : rootGood [7,3,2,2,2,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R50
namespace EFLM31Cases.R51
def plans : List QuadPlan := []
theorem done : rootGood [7,3,3,2,2,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R51
namespace EFLM31Cases.R52
def plans : List QuadPlan := []
theorem done : rootGood [7,3,3,3,2,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R52
namespace EFLM31Cases.R53
def plans : List QuadPlan := []
theorem done : rootGood [7,4,2,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R53
namespace EFLM31Cases.R54
def plans : List QuadPlan := []
theorem done : rootGood [7,4,3,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R54
