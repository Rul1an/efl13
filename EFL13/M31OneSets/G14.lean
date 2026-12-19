module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R70
def plans : List QuadPlan := []
theorem done : rootGood [8,4,2,1,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R70
namespace EFLM31Cases.R71
def plans : List QuadPlan := []
theorem done : rootGood [8,4,3,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R71
namespace EFLM31Cases.R72
def plans : List QuadPlan := []
theorem done : rootGood [8,5,2,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R72
namespace EFLM31Cases.R73
def plans : List QuadPlan := []
theorem done : rootGood [8,5,3,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R73
namespace EFLM31Cases.R74
def plans : List QuadPlan := []
theorem done : rootGood [8,6,1,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R74
