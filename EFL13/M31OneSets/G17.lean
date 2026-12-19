module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R85
def plans : List QuadPlan := []
theorem done : rootGood [9,7,1,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R85
namespace EFLM31Cases.R86
def plans : List QuadPlan := []
theorem done : rootGood [10,2,2,1,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R86
namespace EFLM31Cases.R87
def plans : List QuadPlan := []
theorem done : rootGood [10,3,2,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R87
namespace EFLM31Cases.R88
def plans : List QuadPlan := []
theorem done : rootGood [10,3,3,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R88
namespace EFLM31Cases.R89
def plans : List QuadPlan := []
theorem done : rootGood [10,4,1,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R89
