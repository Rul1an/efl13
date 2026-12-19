module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R55
def plans : List QuadPlan := []
theorem done : rootGood [7,4,3,3,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R55
namespace EFLM31Cases.R56
def plans : List QuadPlan := []
theorem done : rootGood [7,4,4,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R56
namespace EFLM31Cases.R57
def plans : List QuadPlan := []
theorem done : rootGood [7,5,2,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R57
namespace EFLM31Cases.R58
def plans : List QuadPlan := []
theorem done : rootGood [7,5,3,2,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R58
namespace EFLM31Cases.R59
def plans : List QuadPlan := []
theorem done : rootGood [7,5,3,3,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R59
