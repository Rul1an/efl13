module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R90
def plans : List QuadPlan := []
theorem done : rootGood [10,5,1,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R90
namespace EFLM31Cases.R91
def plans : List QuadPlan := []
theorem done : rootGood [11,2,2,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R91
namespace EFLM31Cases.R92
def plans : List QuadPlan := []
theorem done : rootGood [11,3,2,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R92
namespace EFLM31Cases.R93
def plans : List QuadPlan := []
theorem done : rootGood [11,3,3,1,0,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R93
namespace EFLM31Cases.R94
def plans : List QuadPlan := []
theorem done : rootGood [11,4,1,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R94
