module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R60
def plans : List QuadPlan := []
theorem done : rootGood [7,5,4,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R60
namespace EFLM31Cases.R61
def plans : List QuadPlan := []
theorem done : rootGood [7,5,5,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R61
namespace EFLM31Cases.R62
def plans : List QuadPlan := []
theorem done : rootGood [7,6,2,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R62
namespace EFLM31Cases.R63
def plans : List QuadPlan := []
theorem done : rootGood [7,6,3,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R63
namespace EFLM31Cases.R64
def plans : List QuadPlan := []
theorem done : rootGood [7,7,2,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R64
