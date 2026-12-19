module
public import EFL13.M36Bulk.H09B015
public import EFL13.M36Bulk.H09B016
public import EFL13.M36Bulk.H09B017
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N110
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[6,9,8,5,7,3,2,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[6,9,8,5,7,2,0,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[8,1,6,9,7,5,4,2,0,3,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[8,0,6,9,7,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[6,9,8,0,7,3,2,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[8,1,6,9,7,5,3,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[0,9,8,1,7,4,6,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[8,1,0,9,7,5,3,4,6,2,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[8,1,0,9,7,5,3,4,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,34,22,20,17,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N110

namespace EFLM36Bulk.D003N111
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[6,9,8,5,7,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[8,1,0,9,7,5,4,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[8,0,6,9,7,4,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T043.g358,[6,9,8,1,7,3,2,5,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [35,34,22,21,17,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N111

namespace EFLM36Bulk.D003N112
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g436,[0,8,9,1,2,4,7,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[7,8,9,1,0,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[0,8,9,2,1,4,5,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[6,8,9,0,7,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[7,8,9,0,1,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[0,9,8,7,1,4,5,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[0,8,9,1,2,4,5,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[0,9,8,1,7,4,5,3,6,2,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[6,8,9,7,0,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[8,0,2,9,7,4,5,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[8,0,2,7,9,4,5,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[8,0,2,7,9,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[6,8,9,0,4,2,1,3,5,7,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[8,1,0,9,7,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[8,1,2,9,7,5,3,6,4,0,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[8,1,0,7,9,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[8,1,2,7,9,5,3,6,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [35,35,22,20,17,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N112

namespace EFLM36Bulk.D003N113
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g461,[7,8,9,0,1,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T044.g366,[8,0,1,7,9,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [35,35,22,21,16,16,16,0,0,0] [2,2,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N113

namespace EFLM36Bulk.D003N118
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g296,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[5,9,7,6,8,0,1,3,2,4,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[7,9,5,6,8,2,4,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[7,9,5,6,8,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [34,32,20,20,18,17,17,0,0,0] [3,4,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N118

namespace EFLM36Bulk.D003N119
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g295,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[7,9,5,6,8,2,4,1,0,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [34,32,20,20,19,17,16,0,0,0] [3,4,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N119

namespace EFLM36Bulk.D003N120
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g303,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T036.g300,[5,9,7,6,8,0,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[7,9,5,6,8,0,2,4,1,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [34,32,21,20,18,17,16,0,0,0] [3,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N120

namespace EFLM36Bulk.D003N121
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [34,32,21,20,19,16,16,0,0,0] [3,4,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N121

namespace EFLM36Bulk.D003N122
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g308,[5,9,7,6,8,0,1,4,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [34,32,21,21,18,16,16,0,0,0] [3,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N122

namespace EFLM36Bulk.D003N123
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [34,33,20,20,18,17,16,0,0,0] [3,3,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false],[false,true,false,false,true,true,false,false,false],[false,true,false,true,false,true,false,false,false],[false,true,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false],[true,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N124.done,EFLM36Bulk.D003N125.done,EFLM36Bulk.D003N126.done,EFLM36Bulk.D003N127.done,EFLM36Bulk.D003N128.done,EFLM36Bulk.D003N129.done,EFLM36Bulk.D003N130.done,EFLM36Bulk.D003N131.done,EFLM36Bulk.D003N132.done,EFLM36Bulk.D003N133.done,EFLM36Bulk.D003N134.done,EFLM36Bulk.D003N135.done,EFLM36Bulk.D003N136.done,EFLM36Bulk.D003N137.done,True.intro⟩
end EFLM36Bulk.D003N123

namespace EFLM36Bulk.D003N138
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T033.g271,[7,9,0,6,8,1,4,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[7,9,1,6,8,0,4,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[7,9,1,0,8,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[7,0,9,8,6,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[7,1,9,8,0,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[7,9,1,6,8,2,3,5,0,4,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[7,9,0,6,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [34,33,20,20,19,16,16,0,0,0] [3,3,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N138

namespace EFLM36Bulk.D003N139
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g267,[7,9,0,6,8,5,4,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[7,9,0,6,8,5,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[7,9,0,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[7,9,1,0,8,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[7,9,1,0,8,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[7,2,9,8,0,3,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[7,1,9,8,0,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[7,1,9,8,6,3,2,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[7,9,0,6,8,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[7,1,9,8,0,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[7,9,0,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [34,33,21,20,18,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N139
