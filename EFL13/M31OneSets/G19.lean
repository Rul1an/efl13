module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R95
def plans : List QuadPlan := []
theorem done : rootGood [11,5,1,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R95
namespace EFLM31Cases.R96
def plans : List QuadPlan := []
theorem done : rootGood [12,2,1,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R96
namespace EFLM31Cases.R97
def plans : List QuadPlan := []
theorem done : rootGood [12,3,1,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R97
