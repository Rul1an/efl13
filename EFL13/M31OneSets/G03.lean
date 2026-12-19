module
public import EFL13.M31One.Check
@[expose] public section
open EFLM31One EFLM36Census EFLMixedPairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
namespace EFLM31Cases.R15
def plans : List QuadPlan := [⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6)],[],[(0, 4),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6)]⟩]
theorem done : rootGood [4,4,4,3,1,1,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R15
namespace EFLM31Cases.R16
def plans : List QuadPlan := [⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 8),(4, 5)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 8),(4, 5)]⟩,⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 4),(5, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 4),(5, 8)]⟩,⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 3),(4, 7),(5, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 7),(5, 8)]⟩,⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 8)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 8)]⟩]
theorem done : rootGood [5,2,2,2,2,2,1,1,1,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R16
namespace EFLM31Cases.R17
def plans : List QuadPlan := []
theorem done : rootGood [5,3,2,2,2,2,1,1,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R17
namespace EFLM31Cases.R18
def plans : List QuadPlan := []
theorem done : rootGood [5,3,3,2,2,2,1,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R18
namespace EFLM31Cases.R19
def plans : List QuadPlan := []
theorem done : rootGood [5,3,3,3,2,2,0,0,0,0,0,0,0] := by
  apply rootGood_of_list _ plans <;> decide +kernel
end EFLM31Cases.R19
