module
public import EFL13.M36Bulk.H10B007
public import EFL13.M36Bulk.H10B008
public import EFL13.M36Bulk.H10B009
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T060
public import EFL13.M36Tree.T061
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T131
public import EFL13.M36Tree.T132
public import EFL13.M36Tree.T133
public import EFL13.M36Tree.T134
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T141
public import EFL13.M36Tree.T145
@[expose] public section

namespace EFLM36Bulk.D001N133
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1082,[9,11,10,4,5,1,6,2,3,7,0,8,12]⟩,⟨EFLM36Tree.T134.g1082,[9,11,10,4,5,1,2,6,3,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1077,[9,11,10,4,5,2,6,1,3,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1082,[9,11,10,4,5,1,2,3,6,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1077,[9,11,10,4,5,2,6,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1058,[9,11,10,4,5,2,3,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1077,[9,11,10,4,5,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1058,[9,11,10,4,5,2,0,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1063,[9,11,10,4,5,0,6,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1140,[9,11,10,3,4,1,6,2,7,0,5,8,12]⟩,⟨EFLM36Tree.T134.g1087,[9,11,10,4,5,3,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1072,[9,11,10,4,5,3,1,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1067,[9,11,10,4,5,3,0,6,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,11,11,10,8,8,8,8,8,8,0] [3,0,0,1,2,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N133

namespace EFLM36Bulk.D001N135
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,10,10,9,9,9,8,8,8,8,0] [3,1,1,1,1,1,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N136.done,EFLM36Bulk.D001N141.done,EFLM36Bulk.D001N150.done,EFLM36Bulk.D001N151.done,EFLM36Bulk.D001N152.done,EFLM36Bulk.D001N161.done,EFLM36Bulk.D001N162.done,EFLM36Bulk.D001N163.done,EFLM36Bulk.D001N164.done,True.intro⟩
end EFLM36Bulk.D001N135

namespace EFLM36Bulk.D001N165
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,11,10,9,9,8,8,8,8,8,0] [3,0,1,1,1,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N166.done,EFLM36Bulk.D001N171.done,EFLM36Bulk.D001N172.done,EFLM36Bulk.D001N173.done,EFLM36Bulk.D001N174.done,EFLM36Bulk.D001N175.done,True.intro⟩
end EFLM36Bulk.D001N165

namespace EFLM36Bulk.D001N176
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1082,[11,9,10,4,5,1,6,2,3,7,0,8,12]⟩,⟨EFLM36Tree.T134.g1082,[11,9,10,4,5,1,2,6,3,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1077,[11,9,10,4,5,2,6,1,3,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1082,[11,9,10,4,5,1,2,3,6,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1077,[11,9,10,4,5,2,6,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1058,[11,9,10,4,5,2,3,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1077,[11,9,10,4,5,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1058,[11,9,10,4,5,2,0,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1063,[11,9,10,4,5,0,6,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1140,[11,9,10,3,4,1,6,2,7,0,5,8,12]⟩,⟨EFLM36Tree.T134.g1087,[11,9,10,4,5,3,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1072,[11,9,10,4,5,3,1,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1067,[11,9,10,4,5,3,0,6,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,11,11,9,8,8,8,8,8,8,0] [3,0,0,1,2,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N176

namespace EFLM36Bulk.D001N177
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,10,10,9,9,8,8,8,8,8,0] [2,1,1,1,1,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N178.done,EFLM36Bulk.D001N192.done,EFLM36Bulk.D001N193.done,EFLM36Bulk.D001N194.done,EFLM36Bulk.D001N195.done,EFLM36Bulk.D001N196.done,True.intro⟩
end EFLM36Bulk.D001N177

namespace EFLM36Bulk.D001N197
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,11,10,9,8,8,8,8,8,8,0] [2,0,1,1,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N198.done,EFLM36Bulk.D001N199.done,EFLM36Bulk.D001N200.done,EFLM36Bulk.D001N201.done,True.intro⟩
end EFLM36Bulk.D001N197

namespace EFLM36Bulk.D001N202
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1094,[9,10,11,4,5,2,3,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1170,[9,10,11,3,4,6,2,1,8,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1101,[8,10,11,2,3,4,5,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1175,[9,10,11,3,4,1,6,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,11,11,8,8,8,8,8,8,8,0] [2,0,0,2,2,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N202

namespace EFLM36Bulk.D002N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g498,[9,8,10,7,3,0,1,2,4,5,6,11,12]⟩,⟨EFLM36Tree.T061.g500,[9,8,10,7,3,6,1,2,4,5,0,11,12]⟩,⟨EFLM36Tree.T061.g500,[9,8,7,10,3,1,2,6,0,4,5,11,12]⟩,⟨EFLM36Tree.T061.g498,[9,8,7,10,3,0,1,2,4,5,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,true,false,false]] 11 [16,16,11,10,10,10,9,9,9,0,0] [4,4,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N002

namespace EFLM36Bulk.D002N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g497,[9,8,10,7,3,4,0,1,5,6,2,11,12]⟩,⟨EFLM36Tree.T061.g499,[8,9,7,10,3,4,0,5,1,6,2,11,12]⟩,⟨EFLM36Tree.T061.g497,[9,8,7,10,3,4,0,1,5,6,2,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,true,false,false,false]] 11 [16,16,11,11,10,10,9,9,8,0,0] [4,4,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N003

namespace EFLM36Bulk.D002N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g496,[9,8,10,7,3,4,5,0,6,1,2,11,12]⟩,⟨EFLM36Tree.T060.g496,[9,8,7,10,3,4,5,0,6,1,2,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false]] 11 [16,16,11,11,11,10,9,8,8,0,0] [4,4,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N004

namespace EFLM36Bulk.D002N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g495,[8,9,7,10,3,4,5,6,0,1,2,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false]] 11 [16,16,11,11,11,11,8,8,8,0,0] [4,4,0,0,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N005

namespace EFLM36Bulk.D002N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g495,[8,7,10,9,3,4,5,6,0,1,2,11,12]⟩,⟨EFLM36Tree.T060.g496,[9,10,7,8,0,3,4,5,1,2,6,11,12]⟩,⟨EFLM36Tree.T061.g497,[9,10,7,8,0,1,3,4,2,5,6,11,12]⟩,⟨EFLM36Tree.T061.g498,[9,10,7,8,0,1,2,3,4,5,6,11,12]⟩,⟨EFLM36Tree.T069.g568,[9,8,10,7,2,3,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T071.g584,[9,8,10,7,1,2,3,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T070.g571,[9,8,10,7,5,3,0,6,4,1,2,11,12]⟩,⟨EFLM36Tree.T072.g589,[9,8,10,7,5,2,3,6,4,1,0,11,12]⟩,⟨EFLM36Tree.T070.g575,[9,8,10,7,5,1,2,3,4,0,6,11,12]⟩,⟨EFLM36Tree.T070.g573,[9,7,10,8,4,5,0,6,1,2,3,11,12]⟩,⟨EFLM36Tree.T072.g591,[9,8,10,7,4,5,3,6,1,2,0,11,12]⟩,⟨EFLM36Tree.T072.g586,[9,8,10,7,4,5,2,3,1,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false]] 11 [17,16,10,10,10,10,9,9,9,0,0] [3,4,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N006
