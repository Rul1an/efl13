module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R75
def plans : List QuadPlan := []
theorem done : rootGood [8,7,1,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R75
namespace EFLM31Cases.R76
def plans : List QuadPlan := []
theorem done : rootGood [9,2,2,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R76
namespace EFLM31Cases.R77
def plans : List QuadPlan := []
theorem done : rootGood [9,3,2,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R77
namespace EFLM31Cases.R78
def plans : List QuadPlan := []
theorem done : rootGood [9,3,3,2,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R78
namespace EFLM31Cases.R79
def plans : List QuadPlan := []
theorem done : rootGood [9,3,3,3,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R79
