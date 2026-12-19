module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R35
def plans : List QuadPlan := []
theorem done : rootGood [6,3,3,2,2,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R35
namespace EFLM31Cases.R36
def plans : List QuadPlan := []
theorem done : rootGood [6,3,3,3,2,1,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R36
namespace EFLM31Cases.R37
def plans : List QuadPlan := []
theorem done : rootGood [6,3,3,3,3,0,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R37
namespace EFLM31Cases.R38
def plans : List QuadPlan := [⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7)],[],[(1, 7),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6)]⟩]
theorem done : rootGood [6,4,2,2,1,1,1,1,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R38
namespace EFLM31Cases.R39
def plans : List QuadPlan := []
theorem done : rootGood [6,4,3,2,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R39
