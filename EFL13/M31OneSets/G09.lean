module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R45
def plans : List QuadPlan := []
theorem done : rootGood [6,5,4,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R45
namespace EFLM31Cases.R46
def plans : List QuadPlan := []
theorem done : rootGood [6,5,5,1,1,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R46
namespace EFLM31Cases.R47
def plans : List QuadPlan := []
theorem done : rootGood [6,6,2,1,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R47
namespace EFLM31Cases.R48
def plans : List QuadPlan := []
theorem done : rootGood [6,6,3,1,1,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R48
namespace EFLM31Cases.R49
def plans : List QuadPlan := []
theorem done : rootGood [7,2,2,2,2,1,1,1,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R49
