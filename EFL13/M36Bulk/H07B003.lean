module
public import EFL13.M36Bulk.H06B001
public import EFL13.M36Bulk.H06B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
public import EFL13.M36Tree.T144
public import EFL13.M36Tree.T145
public import EFL13.M36Tree.T146
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T150
@[expose] public section

namespace EFLM36Bulk.D001N155
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1049,[11,10,9,5,4,1,2,3,0,6,8,7,12]⟩,⟨EFLM36Tree.T130.g1051,[11,10,9,5,2,3,4,6,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1049,[11,10,9,5,4,1,3,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,2,3,6,0,1,8,7,12]⟩,⟨EFLM36Tree.T130.g1051,[11,10,9,5,2,3,6,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,2,6,3,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1159,[11,10,9,4,5,3,6,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T129.g1041,[11,10,9,5,4,2,0,6,1,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[11,10,9,5,4,2,0,6,3,1,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[11,10,9,4,5,3,2,7,1,6,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,144,136,136,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N155

namespace EFLM36Bulk.D001N156
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1049,[11,10,9,5,4,3,1,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,3,2,6,0,1,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,3,6,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T129.g1046,[11,10,9,5,4,3,0,6,1,2,8,7,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,144,136,136,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N156

namespace EFLM36Bulk.D001N157
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1051,[11,10,9,5,2,6,3,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,6,2,3,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1159,[11,10,9,4,5,6,3,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T130.g1053,[11,10,9,5,4,6,3,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1159,[11,10,9,4,5,6,7,3,1,2,0,8,12]⟩,⟨EFLM36Tree.T142.g1152,[11,10,9,4,5,6,2,7,1,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false]] 7 [144,144,137,136,130,128,0] [1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N157

namespace EFLM36Bulk.D001N158
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1041,[11,10,9,5,4,0,6,2,1,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[11,10,9,5,4,0,6,2,3,1,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[11,10,9,4,5,2,7,3,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1046,[11,10,9,5,4,0,6,3,1,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1152,[11,10,9,4,5,2,7,6,1,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,144,136,136,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N158

namespace EFLM36Bulk.D001N181
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T136.g1102,[10,0,11,2,4,6,7,5,3,8,9,1,12]⟩,⟨EFLM36Tree.T136.g1102,[10,0,11,2,4,6,7,3,5,8,9,1,12]⟩,⟨EFLM36Tree.T145.g1173,[11,10,0,6,2,3,4,5,7,1,8,9,12]⟩,⟨EFLM36Tree.T135.g1096,[6,11,10,0,1,5,3,4,2,7,8,9,12]⟩,⟨EFLM36Tree.T135.g1096,[6,11,10,0,1,5,3,2,4,7,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[10,11,0,2,3,6,4,5,7,8,9,1,12]⟩,⟨EFLM36Tree.T135.g1096,[6,10,11,0,1,4,2,5,3,7,8,9,12]⟩,⟨EFLM36Tree.T135.g1096,[6,10,11,0,1,4,2,3,5,7,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[10,11,0,3,2,6,4,5,7,9,8,1,12]⟩,⟨EFLM36Tree.T146.g1179,[11,2,10,6,3,7,9,4,5,1,8,0,12]⟩,⟨EFLM36Tree.T146.g1180,[11,10,2,6,5,3,4,9,7,1,0,8,12]⟩,⟨EFLM36Tree.T146.g1180,[11,10,2,5,6,3,4,9,7,0,1,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,136,136,132,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N181

namespace EFLM36Bulk.D001N182
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1096,[6,11,10,0,1,3,5,4,2,7,8,9,12]⟩,⟨EFLM36Tree.T135.g1096,[6,11,10,0,1,3,5,2,4,7,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[10,11,0,2,3,4,6,5,7,8,9,1,12]⟩,⟨EFLM36Tree.T136.g1102,[10,11,0,2,4,5,3,6,7,8,9,1,12]⟩,⟨EFLM36Tree.T146.g1180,[11,2,10,6,5,7,9,4,3,1,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,136,136,132,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N182

namespace EFLM36Bulk.D001N183
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1096,[6,10,11,0,1,2,4,5,3,7,8,9,12]⟩,⟨EFLM36Tree.T135.g1096,[6,10,11,0,1,2,4,3,5,7,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[10,11,0,3,2,4,6,5,7,9,8,1,12]⟩,⟨EFLM36Tree.T136.g1102,[10,11,0,2,4,3,5,6,7,8,9,1,12]⟩,⟨EFLM36Tree.T146.g1180,[11,2,10,5,6,7,9,4,3,0,1,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [144,136,136,133,130,128,0] [1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N183

namespace EFLM36Bulk.D001N184
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1179,[11,2,10,6,3,9,7,4,5,1,8,0,12]⟩,⟨EFLM36Tree.T146.g1180,[11,10,2,6,5,4,3,9,7,1,0,8,12]⟩,⟨EFLM36Tree.T146.g1180,[11,10,2,5,6,4,3,9,7,0,1,8,12]⟩,⟨EFLM36Tree.T146.g1180,[11,2,10,6,5,9,7,4,3,1,0,8,12]⟩,⟨EFLM36Tree.T146.g1180,[11,2,10,5,6,9,7,4,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1093,[11,10,0,4,5,1,2,6,7,8,9,3,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] 7 [144,137,136,132,130,128,0] [1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N184

namespace EFLM36Bulk.D001N185
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T145.g1173,[11,0,10,6,2,5,7,3,4,1,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[10,0,11,2,3,5,7,6,4,8,9,1,12]⟩,⟨EFLM36Tree.T145.g1174,[10,0,11,3,2,5,7,6,4,9,8,1,12]⟩,⟨EFLM36Tree.T145.g1174,[10,0,11,2,3,5,7,4,6,8,9,1,12]⟩,⟨EFLM36Tree.T145.g1174,[10,0,11,3,2,5,7,4,6,9,8,1,12]⟩,⟨EFLM36Tree.T144.g1167,[11,10,0,3,4,1,6,5,7,8,9,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,136,136,132,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N185

namespace EFLM36Bulk.D006N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [160,144,136,132,130,129,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[false,false,true,false,false,false],[false,true,false,false,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N007.done,EFLM36Bulk.D006N008.done,EFLM36Bulk.D006N009.done,EFLM36Bulk.D006N010.done,EFLM36Bulk.D006N011.done,EFLM36Bulk.D006N012.done,True.intro⟩
end EFLM36Bulk.D006N006

namespace EFLM36Bulk.D006N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,4,5,6,7,8,9,10,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,3,5,6,7,8,10,9,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,7,5,6,3,8,10,0,11,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,3,5,6,7,10,8,9,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,7,5,6,3,10,8,0,11,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,2,5,6,3,10,0,8,11,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,2,3,5,6,4,0,9,10,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,2,5,6,4,0,10,9,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,2,5,6,4,10,0,9,11,8,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [160,144,136,132,131,128,128] [1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N013

namespace EFLM36Bulk.D006N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,5,4,6,7,8,9,11,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,3,6,7,8,10,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,7,6,3,8,10,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,3,6,7,10,8,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,7,6,3,10,8,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,5,2,6,3,10,0,11,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,2,3,5,4,6,0,9,10,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,2,6,4,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,2,6,4,10,0,11,9,8,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [160,144,136,133,130,128,128] [1,1,1,0,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N014
