module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R65
def plans : List QuadPlan := []
theorem done : rootGood [7,7,3,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R65
namespace EFLM31Cases.R66
def plans : List QuadPlan := []
theorem done : rootGood [8,2,2,2,1,1,1,1,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R66
namespace EFLM31Cases.R67
def plans : List QuadPlan := []
theorem done : rootGood [8,3,2,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R67
namespace EFLM31Cases.R68
def plans : List QuadPlan := []
theorem done : rootGood [8,3,3,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R68
namespace EFLM31Cases.R69
def plans : List QuadPlan := []
theorem done : rootGood [8,3,3,3,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R69
