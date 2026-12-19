module
public import EFL13.M36Bulk.H09B015
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N086
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[6,9,8,5,7,2,3,4,1,0,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[6,9,8,7,5,2,3,4,1,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [34,34,21,21,18,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N086

namespace EFLM36Bulk.D003N087
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g308,[6,9,8,5,7,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,34,21,21,19,16,16,0,0,0] [3,3,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N087

namespace EFLM36Bulk.D003N088
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g310,[5,9,8,6,7,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[5,9,8,6,7,0,1,3,2,4,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[5,9,8,6,7,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[5,9,8,6,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g331,[0,9,8,1,7,5,6,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[8,0,6,9,7,1,5,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[6,9,8,1,7,2,0,4,5,3,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[6,9,8,1,7,2,0,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[6,9,8,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[8,0,6,9,7,1,5,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[6,9,8,1,7,2,0,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[6,9,8,0,7,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[0,9,8,1,7,5,6,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[0,9,8,1,7,5,6,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[0,9,8,2,7,6,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[0,9,8,2,7,6,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,34,20,20,18,17,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N088

namespace EFLM36Bulk.D003N089
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[5,9,8,6,7,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T039.g326,[5,9,8,6,7,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[8,2,0,9,7,1,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[8,1,0,9,7,3,2,5,6,4,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[8,2,0,9,7,3,1,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[8,1,0,9,7,3,4,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[0,9,8,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[0,9,8,1,7,5,6,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[8,1,0,9,7,4,3,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,34,20,20,19,17,16,0,0,0] [2,3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N089

namespace EFLM36Bulk.D003N090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g305,[5,9,8,6,7,1,0,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[5,9,8,6,7,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[6,9,8,5,7,2,0,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[0,9,8,1,7,4,6,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[0,9,8,1,7,4,6,3,2,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[8,0,6,9,7,3,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[6,9,8,0,7,3,2,5,1,4,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[5,9,8,2,7,1,0,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[8,1,0,9,7,4,3,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[0,9,8,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[6,9,8,0,7,3,2,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[0,9,8,1,7,4,6,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[8,1,0,9,7,4,3,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[0,9,8,2,7,4,6,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[8,1,0,9,7,4,3,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [35,34,21,20,18,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N090

namespace EFLM36Bulk.D003N091
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[6,9,8,5,7,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[0,9,8,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[8,2,0,9,7,4,3,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[8,2,0,9,7,4,3,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [35,34,21,20,19,16,16,0,0,0] [2,3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N091

namespace EFLM36Bulk.D003N092
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g310,[6,9,8,5,7,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[6,9,8,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[8,0,6,9,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[6,9,8,1,7,2,3,5,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,34,21,21,18,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N092

namespace EFLM36Bulk.D003N093
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,35,20,20,18,17,16,0,0,0] [2,2,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N094.done,EFLM36Bulk.D003N095.done,EFLM36Bulk.D003N096.done,EFLM36Bulk.D003N097.done,EFLM36Bulk.D003N098.done,EFLM36Bulk.D003N099.done,EFLM36Bulk.D003N100.done,EFLM36Bulk.D003N101.done,EFLM36Bulk.D003N102.done,EFLM36Bulk.D003N103.done,EFLM36Bulk.D003N104.done,True.intro⟩
end EFLM36Bulk.D003N093

namespace EFLM36Bulk.D003N105
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T054.g442,[0,8,9,1,2,4,5,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[0,8,9,2,1,5,4,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T054.g442,[1,8,9,0,2,6,7,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[0,8,9,1,2,5,4,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[1,8,9,0,2,5,6,3,4,7,10,11,12]⟩,⟨EFLM36Tree.T054.g442,[1,8,9,2,0,6,7,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g354,[8,2,3,7,9,1,4,6,0,5,10,11,12]⟩,⟨EFLM36Tree.T043.g354,[8,2,3,7,9,4,1,6,0,5,10,11,12]⟩,⟨EFLM36Tree.T043.g353,[8,2,3,7,9,1,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T038.g312,[8,0,1,7,9,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[8,0,1,9,7,4,2,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[8,0,1,7,9,4,2,5,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [35,35,20,20,19,16,16,0,0,0] [2,2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N105

namespace EFLM36Bulk.D003N106
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g436,[0,9,8,1,2,4,7,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[7,9,8,1,0,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[0,9,8,2,1,4,5,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[6,9,8,0,7,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[7,9,8,0,1,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[0,8,9,7,1,4,5,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[0,9,8,1,2,4,5,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[0,8,9,1,7,4,5,3,6,2,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[6,9,8,7,0,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[8,2,0,9,7,4,5,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[8,2,0,7,9,4,5,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[8,2,0,7,9,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[6,9,8,0,4,2,1,3,5,7,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[8,0,1,9,7,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[8,2,1,9,7,5,3,6,4,0,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[8,0,1,7,9,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[8,2,1,7,9,5,3,6,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,35,21,20,18,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N106

namespace EFLM36Bulk.D003N108
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g294,[6,9,8,5,7,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[6,9,8,7,5,3,2,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,34,22,20,17,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N108

namespace EFLM36Bulk.D003N109
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g300,[6,9,8,5,7,3,2,1,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [34,34,22,21,17,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N109
