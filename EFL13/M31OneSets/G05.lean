module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R25
def plans : List QuadPlan := []
theorem done : rootGood [5,4,4,3,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R25
namespace EFLM31Cases.R26
def plans : List QuadPlan := []
theorem done : rootGood [5,5,2,2,2,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R26
namespace EFLM31Cases.R27
def plans : List QuadPlan := []
theorem done : rootGood [5,5,3,2,2,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R27
namespace EFLM31Cases.R28
def plans : List QuadPlan := []
theorem done : rootGood [5,5,3,3,2,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R28
namespace EFLM31Cases.R29
def plans : List QuadPlan := []
theorem done : rootGood [5,5,4,2,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R29
