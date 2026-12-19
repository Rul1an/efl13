module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R40
def plans : List QuadPlan := []
theorem done : rootGood [6,4,3,3,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R40
namespace EFLM31Cases.R41
def plans : List QuadPlan := []
theorem done : rootGood [6,4,4,1,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R41
namespace EFLM31Cases.R42
def plans : List QuadPlan := []
theorem done : rootGood [6,5,2,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R42
namespace EFLM31Cases.R43
def plans : List QuadPlan := []
theorem done : rootGood [6,5,3,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R43
namespace EFLM31Cases.R44
def plans : List QuadPlan := []
theorem done : rootGood [6,5,3,3,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R44
