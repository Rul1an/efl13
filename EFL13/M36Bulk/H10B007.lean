module
public import EFL13.M36Bulk.H09B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T131
public import EFL13.M36Tree.T132
public import EFL13.M36Tree.T133
public import EFL13.M36Tree.T134
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T141
@[expose] public section

namespace EFLM36Bulk.D001N129
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1083,[9,11,10,5,4,1,6,2,3,7,0,8,12]⟩,⟨EFLM36Tree.T134.g1081,[9,11,10,5,4,1,3,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1078,[9,11,10,5,4,2,6,1,3,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1081,[9,11,10,5,4,1,3,2,6,7,8,0,12]⟩,⟨EFLM36Tree.T133.g1078,[9,11,10,5,4,2,6,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T130.g1056,[9,11,10,5,4,2,3,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1075,[9,11,10,5,4,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1059,[9,11,10,5,4,2,6,0,3,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1062,[9,11,10,5,4,0,3,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1142,[9,11,10,4,3,1,7,6,2,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1064,[9,11,10,5,4,0,6,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1141,[9,11,10,4,3,1,6,2,7,0,5,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [22,21,20,18,17,17,16,16,16,0] [0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N129

namespace EFLM36Bulk.D001N130
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1089,[10,11,9,5,3,6,4,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T133.g1073,[9,11,10,4,3,1,5,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1069,[9,11,10,4,3,0,5,6,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [22,21,20,19,17,16,16,16,16,0] [0,0,1,0,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N130

namespace EFLM36Bulk.D001N131
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1088,[9,11,10,5,3,4,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1071,[9,11,10,5,3,4,2,1,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1068,[9,11,10,5,3,4,6,0,1,7,8,2,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [22,21,21,18,17,16,16,16,16,0] [0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N131

namespace EFLM36Bulk.D001N132
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1085,[9,11,10,4,2,3,5,0,6,7,8,1,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [22,21,21,19,16,16,16,16,16,0] [0,0,0,0,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N132

namespace EFLM36Bulk.D001N136
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [20,20,18,18,18,17,17,17,16,0] [1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N137.done,EFLM36Bulk.D001N138.done,EFLM36Bulk.D001N139.done,EFLM36Bulk.D001N140.done,True.intro⟩
end EFLM36Bulk.D001N136

namespace EFLM36Bulk.D001N141
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [20,20,19,18,18,17,17,16,16,0] [1,1,0,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N142.done,EFLM36Bulk.D001N147.done,EFLM36Bulk.D001N148.done,EFLM36Bulk.D001N149.done,True.intro⟩
end EFLM36Bulk.D001N141

namespace EFLM36Bulk.D001N150
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1074,[11,9,10,6,1,4,5,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1076,[11,10,9,6,3,4,5,1,2,0,8,7,12]⟩,⟨EFLM36Tree.T133.g1076,[11,10,9,3,6,4,5,1,2,8,0,7,12]⟩,⟨EFLM36Tree.T133.g1076,[11,9,10,6,3,4,5,2,1,0,8,7,12]⟩,⟨EFLM36Tree.T133.g1076,[11,9,10,3,6,4,5,2,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1061,[11,9,10,2,3,4,5,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1080,[11,9,10,2,3,4,5,1,6,8,7,0,12]⟩,⟨EFLM36Tree.T131.g1057,[11,9,10,3,6,4,5,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1057,[11,10,9,3,6,4,5,0,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1057,[11,9,10,6,3,4,5,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1143,[11,9,10,7,6,3,4,1,2,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1057,[11,10,9,6,3,4,5,0,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1143,[11,9,10,6,7,3,4,1,2,0,5,8,12]⟩,⟨EFLM36Tree.T130.g1055,[11,9,10,0,6,4,5,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1139,[11,9,10,2,7,3,4,1,6,0,5,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [20,20,19,19,18,17,16,16,16,0] [1,1,0,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N150

namespace EFLM36Bulk.D001N151
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1086,[11,9,10,6,2,3,4,5,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1070,[11,9,10,1,2,3,4,5,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1066,[11,9,10,0,6,3,4,5,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [20,20,19,19,19,16,16,16,16,0] [1,1,0,0,0,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N151

namespace EFLM36Bulk.D001N152
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [21,20,18,18,18,17,17,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N153.done,True.intro⟩
end EFLM36Bulk.D001N152

namespace EFLM36Bulk.D001N161
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1078,[11,10,9,5,6,4,1,3,2,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1078,[11,10,9,5,6,4,3,1,2,0,8,7,12]⟩,⟨EFLM36Tree.T133.g1075,[11,10,9,5,3,4,6,1,2,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1083,[11,10,9,5,6,4,2,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1081,[11,10,9,5,3,4,6,2,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1062,[11,10,9,5,3,4,2,6,0,8,7,1,12]⟩,⟨EFLM36Tree.T134.g1081,[11,10,9,5,3,4,2,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1062,[11,10,9,5,3,4,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T130.g1056,[11,10,9,5,3,4,0,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1064,[11,10,9,5,6,4,2,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1141,[11,10,9,4,6,3,2,7,1,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1059,[11,10,9,5,6,4,0,3,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1142,[11,10,9,4,7,3,2,6,1,0,5,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [21,20,19,18,18,17,16,16,16,0] [0,1,0,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N161

namespace EFLM36Bulk.D001N162
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1088,[11,10,9,5,6,3,4,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1071,[11,10,9,5,2,3,4,1,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1068,[11,10,9,5,6,3,4,0,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [21,20,19,19,18,16,16,16,16,0] [0,1,0,0,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N162

namespace EFLM36Bulk.D001N163
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1077,[11,10,9,4,5,6,1,3,2,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1077,[11,10,9,4,5,6,3,1,2,0,8,7,12]⟩,⟨EFLM36Tree.T133.g1077,[11,10,9,4,5,3,6,1,2,8,0,7,12]⟩,⟨EFLM36Tree.T134.g1082,[11,10,9,4,5,6,2,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1082,[11,10,9,4,5,2,6,3,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1063,[11,10,9,4,5,2,3,6,0,7,8,1,12]⟩,⟨EFLM36Tree.T134.g1082,[11,10,9,4,5,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1063,[11,10,9,4,5,2,6,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T131.g1058,[11,10,9,4,5,3,0,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1063,[11,10,9,4,5,6,2,3,0,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1140,[11,10,9,3,4,6,2,7,1,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1058,[11,10,9,4,5,0,6,3,2,8,7,1,12]⟩,⟨EFLM36Tree.T141.g1140,[11,10,9,3,4,2,7,6,1,0,5,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [21,21,18,18,18,17,16,16,16,0] [0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N163
