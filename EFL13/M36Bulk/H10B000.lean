module
public import EFL13.M36Bulk.H09B000
public import EFL13.M36Bulk.H09B001
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T119
@[expose] public section

namespace EFLM36Bulk.D000N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false]] 10 [20,20,20,18,18,18,18,17,16,16] [1,1,1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N004.done,EFLM36Bulk.D000N023.done,EFLM36Bulk.D000N027.done,EFLM36Bulk.D000N036.done,True.intro⟩
end EFLM36Bulk.D000N003

namespace EFLM36Bulk.D000N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,20,20,19,18,18,18,16,16,16] [1,1,1,0,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N046.done,EFLM36Bulk.D000N055.done,EFLM36Bulk.D000N056.done,True.intro⟩
end EFLM36Bulk.D000N045

namespace EFLM36Bulk.D000N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,18,18,18,18,16,16,16] [0,1,1,1,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N058.done,True.intro⟩
end EFLM36Bulk.D000N057

namespace EFLM36Bulk.D000N070
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,18,18,18,16,16,16,16] [1,1,1,1,1,1,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N071.done,EFLM36Bulk.D000N085.done,EFLM36Bulk.D000N086.done,True.intro⟩
end EFLM36Bulk.D000N070

namespace EFLM36Bulk.D000N088
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [22,20,20,18,18,16,16,16,16,16] [0,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N089.done,True.intro⟩
end EFLM36Bulk.D000N088

namespace EFLM36Bulk.D000N097
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false]] 10 [20,20,18,18,18,17,16,16,16,16] [1,1,1,1,1,1,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N098.done,EFLM36Bulk.D000N114.done,EFLM36Bulk.D000N115.done,EFLM36Bulk.D000N116.done,True.intro⟩
end EFLM36Bulk.D000N097

namespace EFLM36Bulk.D000N117
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false]] 10 [20,20,19,18,18,16,16,16,16,16] [1,1,0,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N118.done,EFLM36Bulk.D000N119.done,EFLM36Bulk.D000N120.done,True.intro⟩
end EFLM36Bulk.D000N117

namespace EFLM36Bulk.D000N121
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,18,18,18,16,16,16,16,16] [0,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N122.done,True.intro⟩
end EFLM36Bulk.D000N121

namespace EFLM36Bulk.D000N126
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,18,18,16,16,16,16,16,16] [1,1,1,1,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N127.done,EFLM36Bulk.D000N131.done,EFLM36Bulk.D000N132.done,True.intro⟩
end EFLM36Bulk.D000N126

namespace EFLM36Bulk.D001N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g964,[11,9,10,7,6,2,8,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g964,[11,9,10,7,2,8,6,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g964,[11,9,10,6,7,2,8,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g964,[11,9,10,6,2,8,7,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g964,[11,9,10,2,8,7,6,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g964,[11,9,10,2,8,6,7,3,4,5,0,1,12]⟩,⟨EFLM36Tree.T119.g961,[11,9,10,1,7,2,8,3,4,5,0,6,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[false,false,false,false,true,true,true,false,true,false]] 10 [20,20,20,20,19,19,19,18,17,0] [1,1,1,1,0,0,0,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N003

namespace EFLM36Bulk.D001N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g910,[11,9,10,1,2,0,7,3,4,5,6,8,12]⟩,⟨EFLM36Tree.T112.g910,[11,9,10,1,0,7,2,3,4,5,6,8,12]⟩,⟨EFLM36Tree.T112.g910,[11,9,10,0,7,1,2,3,4,5,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[false,false,false,false,true,true,true,true,false,false]] 10 [20,20,20,20,19,19,19,19,16,0] [1,1,1,1,0,0,0,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N004

namespace EFLM36Bulk.D001N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g965,[11,10,9,5,6,7,8,3,4,1,2,0,12]⟩,⟨EFLM36Tree.T119.g962,[11,10,9,5,6,2,8,3,4,1,7,0,12]⟩,⟨EFLM36Tree.T119.g965,[11,10,9,5,7,6,8,3,4,1,2,0,12]⟩,⟨EFLM36Tree.T119.g965,[11,10,9,5,7,8,6,3,4,1,2,0,12]⟩,⟨EFLM36Tree.T119.g963,[11,10,9,5,7,2,8,3,4,1,6,0,12]⟩,⟨EFLM36Tree.T119.g962,[11,10,9,5,2,8,6,3,4,1,7,0,12]⟩,⟨EFLM36Tree.T119.g963,[11,10,9,5,2,8,7,3,4,1,6,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,false,false,false,true,true,false,false,true,false]] 10 [21,20,20,20,19,19,18,18,17,0] [0,1,1,1,0,0,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N005
