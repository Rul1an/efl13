module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R20
def plans : List QuadPlan := []
theorem done : rootGood [5,4,2,2,2,1,1,1,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R20
namespace EFLM31Cases.R21
def plans : List QuadPlan := []
theorem done : rootGood [5,4,3,2,2,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R21
namespace EFLM31Cases.R22
def plans : List QuadPlan := []
theorem done : rootGood [5,4,3,3,2,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R22
namespace EFLM31Cases.R23
def plans : List QuadPlan := []
theorem done : rootGood [5,4,3,3,3,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R23
namespace EFLM31Cases.R24
def plans : List QuadPlan := []
theorem done : rootGood [5,4,4,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R24
