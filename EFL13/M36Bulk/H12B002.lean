module
public import EFL13.M36Bulk.H11B013
public import EFL13.M36Bulk.H11B014
public import EFL13.M36Bulk.H11B015
public import EFL13.M36Bulk.H11B016
public import EFL13.M36Bulk.H11B017
public import EFL13.M36Bulk.H11B018
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T000
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T003
public import EFL13.M36Tree.T004
public import EFL13.M36Tree.T006
public import EFL13.M36Tree.T021
public import EFL13.M36Tree.T022
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T025
public import EFL13.M36Tree.T026
public import EFL13.M36Tree.T058
public import EFL13.M36Tree.T059
public import EFL13.M36Tree.T061
@[expose] public section

namespace EFLM36Bulk.D008N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false]] 12 [9,8,5,5,5,5,5,4,4,4,0,0] [3,4,1,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N003.done,EFLM36Bulk.D008N004.done,EFLM36Bulk.D008N005.done,EFLM36Bulk.D008N006.done,EFLM36Bulk.D008N007.done,EFLM36Bulk.D008N014.done,EFLM36Bulk.D008N015.done,True.intro⟩
end EFLM36Bulk.D008N002

namespace EFLM36Bulk.D008N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,9,5,5,5,5,4,4,4,4,0,0] [3,3,1,1,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N017.done,EFLM36Bulk.D008N025.done,EFLM36Bulk.D008N034.done,EFLM36Bulk.D008N035.done,EFLM36Bulk.D008N036.done,EFLM36Bulk.D008N052.done,EFLM36Bulk.D008N058.done,True.intro⟩
end EFLM36Bulk.D008N016

namespace EFLM36Bulk.D009N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T021.g180,[9,6,7,8,0,1,2,3,4,5,10,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,true,true,false,false,false]] 12 [8,8,8,5,5,5,5,5,5,0,0,0] [4,4,4,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N001

namespace EFLM36Bulk.D009N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T022.g186,[9,6,8,7,1,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T021.g181,[9,7,6,8,3,0,1,4,5,2,10,11,12]⟩,⟨EFLM36Tree.T021.g182,[9,7,6,8,2,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T021.g175,[9,0,8,7,4,5,1,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T021.g175,[9,0,7,8,1,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T025.g214,[9,0,8,7,4,2,3,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T025.g214,[9,0,7,8,2,3,4,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T023.g194,[9,0,7,8,2,3,4,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T021.g176,[9,0,7,8,6,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T026.g215,[9,0,7,8,5,3,4,1,6,2,10,11,12]⟩,⟨EFLM36Tree.T026.g218,[9,0,8,7,5,4,2,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T026.g218,[9,0,7,8,5,2,3,4,6,1,10,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,true,true,false,false,false,false]] 12 [9,8,8,5,5,5,5,5,4,0,0,0] [3,4,4,1,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N002

namespace EFLM36Bulk.D009N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false]] 12 [9,9,8,5,5,5,5,4,4,0,0,0] [3,3,4,1,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N004.done,EFLM36Bulk.D009N005.done,EFLM36Bulk.D009N006.done,EFLM36Bulk.D009N007.done,EFLM36Bulk.D009N008.done,EFLM36Bulk.D009N009.done,EFLM36Bulk.D009N010.done,EFLM36Bulk.D009N011.done,EFLM36Bulk.D009N012.done,EFLM36Bulk.D009N013.done,EFLM36Bulk.D009N021.done,True.intro⟩
end EFLM36Bulk.D009N003

namespace EFLM36Bulk.D009N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,9,9,5,5,5,4,4,4,0,0,0] [3,3,3,1,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N023.done,EFLM36Bulk.D009N024.done,EFLM36Bulk.D009N025.done,EFLM36Bulk.D009N026.done,EFLM36Bulk.D009N027.done,EFLM36Bulk.D009N036.done,EFLM36Bulk.D009N045.done,EFLM36Bulk.D009N046.done,EFLM36Bulk.D009N059.done,True.intro⟩
end EFLM36Bulk.D009N022

namespace EFLM36Bulk.D010N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T006.g60,[8,0,1,6,7,4,5,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T004.g40,[8,6,0,5,7,2,1,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T004.g40,[8,0,6,5,7,2,1,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T003.g35,[8,0,5,6,7,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T006.g55,[8,0,4,6,7,2,3,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,true,true,false,false,false,false]] 12 [9,9,8,8,5,5,5,5,0,0,0,0] [3,3,4,4,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N001

namespace EFLM36Bulk.D010N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false]] 12 [9,9,9,8,5,5,5,4,0,0,0,0] [3,3,3,4,1,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D010N003.done,EFLM36Bulk.D010N004.done,EFLM36Bulk.D010N005.done,EFLM36Bulk.D010N006.done,EFLM36Bulk.D010N007.done,EFLM36Bulk.D010N008.done,EFLM36Bulk.D010N009.done,EFLM36Bulk.D010N010.done,EFLM36Bulk.D010N011.done,EFLM36Bulk.D010N012.done,EFLM36Bulk.D010N013.done,True.intro⟩
end EFLM36Bulk.D010N002

namespace EFLM36Bulk.D010N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,9,9,9,5,5,4,4,0,0,0,0] [3,3,3,3,1,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D010N015.done,EFLM36Bulk.D010N016.done,EFLM36Bulk.D010N017.done,EFLM36Bulk.D010N018.done,EFLM36Bulk.D010N019.done,EFLM36Bulk.D010N020.done,EFLM36Bulk.D010N032.done,EFLM36Bulk.D010N033.done,True.intro⟩
end EFLM36Bulk.D010N014

namespace EFLM36Bulk.D011N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g16,[7,5,0,3,4,6,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g17,[7,0,4,1,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g11,[7,1,5,0,3,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g8,[7,5,0,1,4,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g17,[7,4,0,1,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g8,[7,0,5,4,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g17,[7,4,1,0,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g8,[7,0,4,5,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g8,[7,4,0,1,5,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g12,[7,1,4,5,2,6,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g16,[7,0,3,4,5,6,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g11,[7,0,3,5,1,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g11,[7,0,5,3,1,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g7,[7,0,4,5,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g11,[7,5,1,0,3,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g11,[7,5,0,3,1,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g7,[7,4,0,5,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g7,[7,4,5,0,1,6,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,true,true,false,false,false,false,false]] 12 [9,9,9,9,8,5,5,0,0,0,0,0] [3,3,3,3,4,1,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N001

namespace EFLM36Bulk.D011N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,9,9,9,9,5,4,0,0,0,0,0] [3,3,3,3,3,1,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D011N003.done,EFLM36Bulk.D011N004.done,EFLM36Bulk.D011N005.done,EFLM36Bulk.D011N006.done,True.intro⟩
end EFLM36Bulk.D011N002

namespace EFLM36Bulk.D013N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g503,[9,10,3,4,5,0,1,2,6,7,8,11,12]⟩,⟨EFLM36Tree.T061.g502,[9,10,3,4,5,1,0,6,7,2,8,11,12]⟩,⟨EFLM36Tree.T061.g502,[9,10,3,4,5,0,6,1,7,2,8,11,12]⟩,⟨EFLM36Tree.T058.g474,[9,10,3,4,5,6,1,2,0,7,8,11,12]⟩,⟨EFLM36Tree.T058.g475,[9,10,3,4,5,6,1,0,7,2,8,11,12]⟩,⟨EFLM36Tree.T058.g475,[9,10,3,4,5,6,0,1,7,2,8,11,12]⟩,⟨EFLM36Tree.T058.g474,[10,9,3,4,5,6,0,7,1,2,8,11,12]⟩,⟨EFLM36Tree.T059.g480,[9,10,2,3,4,5,6,1,7,8,0,11,12]⟩,⟨EFLM36Tree.T058.g479,[9,10,1,2,3,4,5,6,0,7,8,11,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false]] 12 [12,5,5,5,5,5,5,4,4,4,0,0] [6,1,1,1,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N001
