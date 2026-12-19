module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R80
def plans : List QuadPlan := []
theorem done : rootGood [9,4,2,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R80
namespace EFLM31Cases.R81
def plans : List QuadPlan := []
theorem done : rootGood [9,4,3,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R81
namespace EFLM31Cases.R82
def plans : List QuadPlan := []
theorem done : rootGood [9,5,2,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R82
namespace EFLM31Cases.R83
def plans : List QuadPlan := []
theorem done : rootGood [9,5,3,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R83
namespace EFLM31Cases.R84
def plans : List QuadPlan := []
theorem done : rootGood [9,6,1,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R84
