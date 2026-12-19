module
public import EFL13.M36Bulk.H09B003
public import EFL13.M36Bulk.H09B004
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T131
public import EFL13.M36Tree.T132
public import EFL13.M36Tree.T133
public import EFL13.M36Tree.T134
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T141
public import EFL13.M36Tree.T144
public import EFL13.M36Tree.T145
public import EFL13.M36Tree.T146
@[expose] public section

namespace EFLM36Bulk.D001N164
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1087,[11,10,9,4,5,3,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1072,[11,10,9,4,5,3,1,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1067,[11,10,9,4,5,3,0,6,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,19,18,18,16,16,16,16,0] [0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N164

namespace EFLM36Bulk.D001N166
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [22,20,18,18,17,17,17,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N167.done,True.intro⟩
end EFLM36Bulk.D001N166

namespace EFLM36Bulk.D001N171
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1083,[11,9,10,5,6,4,1,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T133.g1078,[11,9,10,5,6,4,2,1,3,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1081,[11,9,10,5,3,4,1,6,2,8,7,0,12]⟩,⟨EFLM36Tree.T133.g1078,[11,9,10,5,6,4,2,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T134.g1081,[11,9,10,5,3,4,1,2,6,8,7,0,12]⟩,⟨EFLM36Tree.T130.g1056,[11,9,10,5,3,4,2,0,6,8,7,1,12]⟩,⟨EFLM36Tree.T133.g1075,[11,9,10,5,3,4,2,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T131.g1062,[11,9,10,5,3,4,0,6,2,8,7,1,12]⟩,⟨EFLM36Tree.T131.g1059,[11,9,10,5,6,4,2,0,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1142,[11,9,10,4,7,3,1,2,6,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1064,[11,9,10,5,6,4,0,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1141,[11,9,10,4,6,3,1,2,7,0,5,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [22,20,19,18,17,17,16,16,16,0] [0,1,0,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N171

namespace EFLM36Bulk.D001N172
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1088,[11,9,10,5,6,3,4,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T132.g1071,[11,9,10,5,2,3,4,1,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1068,[11,9,10,5,6,3,4,0,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [22,20,19,19,17,16,16,16,16,0] [0,1,0,0,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N172

namespace EFLM36Bulk.D001N173
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T133.g1079,[11,10,9,5,4,6,1,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T134.g1084,[11,9,10,4,5,1,2,6,3,7,8,0,12]⟩,⟨EFLM36Tree.T134.g1084,[11,9,10,4,5,2,1,6,3,8,7,0,12]⟩,⟨EFLM36Tree.T134.g1084,[11,9,10,4,5,1,2,3,6,7,8,0,12]⟩,⟨EFLM36Tree.T134.g1084,[11,9,10,4,5,2,1,3,6,8,7,0,12]⟩,⟨EFLM36Tree.T131.g1060,[11,9,10,4,5,2,3,0,6,7,8,1,12]⟩,⟨EFLM36Tree.T133.g1079,[11,9,10,4,5,2,3,6,1,8,0,7,12]⟩,⟨EFLM36Tree.T132.g1065,[11,9,10,4,5,2,0,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T132.g1065,[11,9,10,4,5,0,2,6,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1144,[11,9,10,3,4,1,2,6,7,0,5,8,12]⟩,⟨EFLM36Tree.T131.g1060,[11,10,9,5,4,0,6,2,3,7,8,1,12]⟩,⟨EFLM36Tree.T141.g1138,[11,9,10,3,4,1,6,2,7,0,5,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [22,21,18,18,17,17,16,16,16,0] [0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N173

namespace EFLM36Bulk.D001N174
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1089,[11,10,9,5,4,3,6,2,0,8,7,1,12]⟩,⟨EFLM36Tree.T133.g1073,[11,9,10,4,5,3,1,2,8,0,6,7,12]⟩,⟨EFLM36Tree.T132.g1069,[11,9,10,4,5,3,0,6,1,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [22,21,19,18,17,16,16,16,16,0] [0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N174

namespace EFLM36Bulk.D001N175
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T134.g1085,[11,9,10,4,5,2,3,0,6,7,8,1,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [22,21,19,19,16,16,16,16,16,0] [0,0,0,0,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N175

namespace EFLM36Bulk.D001N178
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [20,20,18,18,17,17,16,16,16,0] [1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N179.done,EFLM36Bulk.D001N189.done,EFLM36Bulk.D001N190.done,EFLM36Bulk.D001N191.done,True.intro⟩
end EFLM36Bulk.D001N178

namespace EFLM36Bulk.D001N192
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1183,[11,0,10,6,4,5,7,3,1,9,2,8,12]⟩,⟨EFLM36Tree.T146.g1183,[11,0,10,4,6,5,7,3,9,1,2,8,12]⟩,⟨EFLM36Tree.T146.g1182,[11,10,0,6,3,5,4,7,1,8,9,2,12]⟩,⟨EFLM36Tree.T135.g1091,[11,6,10,4,5,1,0,2,8,9,7,3,12]⟩,⟨EFLM36Tree.T135.g1090,[11,10,6,5,2,1,4,0,9,7,8,3,12]⟩,⟨EFLM36Tree.T135.g1090,[11,10,6,2,5,1,4,0,7,9,8,3,12]⟩,⟨EFLM36Tree.T135.g1090,[11,6,10,5,2,1,0,4,9,7,8,3,12]⟩,⟨EFLM36Tree.T135.g1090,[11,6,10,2,5,1,0,4,7,9,8,3,12]⟩,⟨EFLM36Tree.T146.g1181,[11,10,1,5,4,6,3,8,0,9,7,2,12]⟩,⟨EFLM36Tree.T136.g1097,[11,7,10,4,5,2,0,3,9,6,8,1,12]⟩,⟨EFLM36Tree.T145.g1172,[11,10,1,3,4,6,2,8,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[11,0,10,4,6,5,7,1,9,2,3,8,12]⟩,⟨EFLM36Tree.T144.g1165,[11,8,10,4,6,3,2,1,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[11,10,0,4,6,5,1,7,9,2,3,8,12]⟩,⟨EFLM36Tree.T144.g1165,[11,10,8,4,6,3,1,2,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[11,0,10,6,4,5,7,1,9,2,3,8,12]⟩,⟨EFLM36Tree.T144.g1165,[11,8,10,6,4,3,2,1,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1162,[11,10,0,4,6,5,1,9,2,7,8,3,12]⟩,⟨EFLM36Tree.T146.g1178,[11,10,0,6,4,5,1,7,9,2,3,8,12]⟩,⟨EFLM36Tree.T144.g1165,[11,10,8,6,4,3,1,2,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1162,[11,10,0,6,4,5,1,9,2,7,8,3,12]⟩,⟨EFLM36Tree.T146.g1177,[11,0,10,1,6,5,7,4,2,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1163,[11,8,10,1,6,3,2,4,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1161,[11,10,0,1,6,5,4,9,2,7,8,3,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [20,20,19,18,17,16,16,16,16,0] [1,1,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N192

namespace EFLM36Bulk.D001N193
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1094,[11,9,10,2,3,4,5,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1170,[11,9,10,6,2,3,4,1,8,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1101,[11,8,10,4,5,2,3,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1175,[11,9,10,1,6,3,4,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [20,20,19,19,16,16,16,16,16,0] [1,1,0,0,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N193

namespace EFLM36Bulk.D001N194
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1182,[10,11,0,5,4,6,3,7,9,1,8,2,12]⟩,⟨EFLM36Tree.T146.g1183,[0,11,10,5,7,6,4,3,2,1,9,8,12]⟩,⟨EFLM36Tree.T146.g1183,[0,11,10,5,7,4,6,3,2,9,1,8,12]⟩,⟨EFLM36Tree.T135.g1090,[10,11,6,1,4,5,2,0,8,9,7,3,12]⟩,⟨EFLM36Tree.T135.g1090,[10,11,6,1,4,2,5,0,8,7,9,3,12]⟩,⟨EFLM36Tree.T135.g1091,[6,11,10,1,0,4,5,2,7,8,9,3,12]⟩,⟨EFLM36Tree.T136.g1097,[7,11,10,2,0,4,5,3,6,9,8,1,12]⟩,⟨EFLM36Tree.T135.g1090,[6,11,10,1,0,5,2,4,7,9,8,3,12]⟩,⟨EFLM36Tree.T146.g1178,[0,11,10,5,7,4,6,1,2,9,8,3,12]⟩,⟨EFLM36Tree.T135.g1090,[6,11,10,1,0,2,5,4,7,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1165,[8,11,10,3,2,4,6,1,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[0,11,10,5,7,6,4,1,2,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1165,[8,11,10,3,2,6,4,1,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1177,[0,11,10,5,7,1,6,4,2,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1163,[8,11,10,3,2,1,6,4,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1181,[10,11,1,6,3,5,4,8,0,9,7,2,12]⟩,⟨EFLM36Tree.T145.g1172,[10,11,1,6,2,3,4,8,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1161,[10,11,0,5,4,1,6,9,2,7,8,3,12]⟩,⟨EFLM36Tree.T146.g1178,[10,11,0,5,1,6,4,7,9,2,3,8,12]⟩,⟨EFLM36Tree.T144.g1165,[10,11,8,3,1,6,4,2,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1162,[10,11,0,5,1,6,4,9,2,7,8,3,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [21,20,18,18,17,16,16,16,16,0] [0,1,1,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N194

namespace EFLM36Bulk.D001N195
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1095,[10,11,9,4,2,5,3,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1171,[10,11,9,3,2,4,6,8,1,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1100,[10,11,8,2,4,3,5,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1176,[10,11,9,3,1,4,6,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [21,20,19,18,16,16,16,16,16,0] [0,1,0,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N195
