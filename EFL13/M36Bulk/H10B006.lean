module
public import EFL13.M36Bulk.H09B002
public import EFL13.M36Bulk.H09B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T131
public import EFL13.M36Tree.T132
public import EFL13.M36Tree.T133
public import EFL13.M36Tree.T134
public import EFL13.M36Tree.T141
@[expose] public section

namespace EFLM36Bulk.D001N086
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T117.g947,[9,11,10,4,2,3,5,6,0,7,8,1,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false]] 10 [22,21,21,19,19,16,16,16,16,0] [0,0,0,0,0,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N086

namespace EFLM36Bulk.D001N090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [20,20,20,18,18,17,17,17,16,0] [1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N091.done,EFLM36Bulk.D001N092.done,EFLM36Bulk.D001N093.done,EFLM36Bulk.D001N094.done,True.intro⟩
end EFLM36Bulk.D001N090

namespace EFLM36Bulk.D001N095
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false]] 10 [20,20,20,19,18,17,17,16,16,0] [1,1,1,0,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N096.done,EFLM36Bulk.D001N102.done,EFLM36Bulk.D001N103.done,EFLM36Bulk.D001N104.done,True.intro⟩
end EFLM36Bulk.D001N095

namespace EFLM36Bulk.D001N105
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1077,[10,11,9,6,1,3,4,5,2,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1077,[10,11,9,6,3,1,4,5,2,0,8,7,12]⟩,⟨EFLM36Tree.T133.g1077,[10,11,9,3,6,1,4,5,2,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1082,[10,11,9,6,2,3,4,5,1,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1082,[10,11,9,2,6,3,4,5,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1063,[10,11,9,2,3,6,4,5,0,7,8,1,12]⟩,⟨EFLM36Tree.T134.g1082,[10,11,9,2,3,6,4,5,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1063,[10,11,9,2,6,3,4,5,0,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1058,[10,11,9,3,0,6,4,5,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1063,[10,11,9,6,2,3,4,5,0,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1140,[10,11,9,6,2,7,3,4,1,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1058,[10,11,9,0,6,3,4,5,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1140,[10,11,9,2,7,6,3,4,1,0,5,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [20,20,20,19,19,17,16,16,16,0] [1,1,1,0,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N105

namespace EFLM36Bulk.D001N106
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [21,20,20,18,18,17,17,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N107.done,True.intro⟩
end EFLM36Bulk.D001N106

namespace EFLM36Bulk.D001N116
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1075,[10,11,9,4,6,1,5,3,2,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1078,[10,11,9,4,1,3,5,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1078,[10,11,9,4,3,1,5,6,2,8,7,0,12]⟩,⟨EFLM36Tree.T134.g1081,[10,11,9,4,6,2,5,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1081,[10,11,9,4,2,6,5,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1064,[10,11,9,4,2,3,5,6,0,7,8,1,12]⟩,⟨EFLM36Tree.T134.g1083,[10,11,9,4,2,3,5,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1062,[10,11,9,4,2,6,5,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1059,[10,11,9,4,3,0,5,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1062,[10,11,9,4,6,2,5,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1142,[10,11,9,3,6,2,4,7,1,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1059,[10,11,9,4,0,3,5,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1142,[10,11,9,3,2,6,4,7,1,0,5,8,12]⟩,⟨EFLM36Tree.T130.g1056,[10,11,9,4,0,6,5,3,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1141,[10,11,9,3,2,7,4,6,1,0,5,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [21,20,20,19,18,17,16,16,16,0] [0,1,1,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N116

namespace EFLM36Bulk.D001N117
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1087,[10,11,9,3,6,2,4,5,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1072,[10,11,9,3,1,2,4,5,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1067,[10,11,9,3,0,6,4,5,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [21,20,20,19,19,16,16,16,16,0] [0,1,1,0,0,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N117

namespace EFLM36Bulk.D001N118
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1076,[10,11,9,4,5,1,6,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T133.g1076,[10,11,9,4,5,1,3,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1074,[9,11,10,4,5,2,6,1,3,8,0,7,12]⟩,⟨EFLM36Tree.T133.g1080,[9,11,10,4,5,1,2,3,6,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1076,[9,11,10,4,5,2,6,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1057,[9,11,10,4,5,2,3,6,0,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1076,[9,11,10,4,5,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1057,[9,11,10,4,5,2,6,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T130.g1055,[9,11,10,4,5,2,0,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1061,[9,11,10,4,5,0,2,3,6,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1139,[9,11,10,3,4,1,2,7,6,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1057,[10,11,9,4,5,0,6,3,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1143,[9,11,10,3,4,1,6,7,2,0,5,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [21,21,20,18,18,17,16,16,16,0] [0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N118

namespace EFLM36Bulk.D001N119
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1088,[10,11,9,3,4,2,5,6,8,0,1,7,12]⟩,⟨EFLM36Tree.T132.g1071,[10,11,9,3,4,1,5,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1068,[10,11,9,3,4,0,5,6,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [21,21,20,19,18,16,16,16,16,0] [0,0,1,0,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N119

namespace EFLM36Bulk.D001N120
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1086,[9,11,10,3,4,5,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1070,[9,11,10,3,4,5,1,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1066,[9,11,10,3,4,5,0,6,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,21,18,18,16,16,16,16,0] [0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N120

namespace EFLM36Bulk.D001N122
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [22,20,20,18,17,17,17,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N123.done,True.intro⟩
end EFLM36Bulk.D001N122

namespace EFLM36Bulk.D001N128
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1079,[10,11,9,5,6,1,4,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T134.g1084,[9,11,10,4,1,2,5,6,3,7,8,0,12]⟩,⟨EFLM36Tree.T134.g1084,[9,11,10,4,2,1,5,6,3,8,7,0,12]⟩,⟨EFLM36Tree.T134.g1084,[9,11,10,4,1,2,5,3,6,7,8,0,12]⟩,⟨EFLM36Tree.T134.g1084,[9,11,10,4,2,1,5,3,6,8,7,0,12]⟩,⟨EFLM36Tree.T131.g1060,[9,11,10,4,2,3,5,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1079,[9,11,10,4,2,3,5,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T132.g1065,[9,11,10,4,2,0,5,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T132.g1065,[9,11,10,4,0,2,5,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1144,[9,11,10,3,1,2,4,6,7,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1060,[10,11,9,5,0,6,4,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1138,[9,11,10,3,1,6,4,2,7,0,5,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [22,20,20,19,17,17,16,16,16,0] [0,1,1,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N128
