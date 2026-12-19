module
public import EFL13.M36Bulk.H07B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
public import EFL13.M36Tree.T144
public import EFL13.M36Tree.T145
public import EFL13.M36Tree.T146
@[expose] public section

namespace EFLM36Bulk.D001N168
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1046,[11,9,10,5,4,1,2,3,0,6,8,7,12]⟩,⟨EFLM36Tree.T129.g1046,[11,9,10,5,4,1,2,0,6,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[11,9,10,5,4,1,3,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[11,9,10,5,4,1,3,0,6,2,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,9,10,5,4,1,0,6,2,3,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,9,10,5,4,1,0,6,3,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1152,[11,9,10,4,5,3,1,6,2,7,0,8,12]⟩,⟨EFLM36Tree.T129.g1041,[11,9,10,5,4,3,1,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[11,9,10,5,4,3,1,0,6,2,8,7,12]⟩,⟨EFLM36Tree.T130.g1051,[11,9,10,5,2,1,0,6,3,4,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[11,9,10,5,4,0,1,6,2,3,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[11,9,10,5,4,0,1,6,3,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1152,[11,9,10,4,5,1,3,6,2,7,0,8,12]⟩,⟨EFLM36Tree.T130.g1051,[11,9,10,5,2,0,1,6,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1159,[11,9,10,4,5,1,2,6,7,3,0,8,12]⟩,⟨EFLM36Tree.T130.g1049,[11,9,10,5,4,0,6,1,2,3,8,7,12]⟩,⟨EFLM36Tree.T130.g1049,[11,9,10,5,4,0,6,1,3,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[11,9,10,4,5,1,6,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T130.g1049,[11,9,10,5,4,0,6,3,1,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[11,9,10,4,5,1,6,2,7,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,68,68,68,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N168

namespace EFLM36Bulk.D001N169
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1043,[11,9,10,5,6,1,3,0,4,2,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[11,9,10,5,6,1,3,0,2,4,7,8,12]⟩,⟨EFLM36Tree.T142.g1146,[11,9,10,4,7,5,3,2,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1048,[11,9,10,5,6,1,2,0,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1154,[11,9,10,4,7,3,1,2,6,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1154,[11,9,10,4,7,1,3,2,6,5,8,0,12]⟩,⟨EFLM36Tree.T142.g1150,[11,9,10,4,7,1,6,2,5,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,69,68,68,64,64,0] [1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N169

namespace EFLM36Bulk.D001N170
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1054,[11,9,10,5,6,0,1,3,4,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[11,9,10,5,6,0,1,3,2,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[11,9,10,4,6,1,3,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T130.g1054,[11,9,10,5,6,0,1,2,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[11,9,10,4,6,1,3,2,7,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1160,[11,9,10,4,7,2,1,6,5,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,68,68,68,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N170

namespace EFLM36Bulk.D001N180
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,68,68,66,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,true,false,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N181.done,EFLM36Bulk.D001N182.done,EFLM36Bulk.D001N183.done,EFLM36Bulk.D001N184.done,EFLM36Bulk.D001N185.done,True.intro⟩
end EFLM36Bulk.D001N180

namespace EFLM36Bulk.D001N186
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T136.g1102,[0,10,11,6,7,2,4,5,3,1,8,9,12]⟩,⟨EFLM36Tree.T136.g1102,[0,10,11,6,7,2,4,3,5,1,8,9,12]⟩,⟨EFLM36Tree.T145.g1173,[10,11,0,3,4,6,2,5,7,9,1,8,12]⟩,⟨EFLM36Tree.T136.g1103,[10,11,0,2,3,4,5,6,7,8,9,1,12]⟩,⟨EFLM36Tree.T136.g1098,[11,10,0,4,5,3,2,7,6,9,8,1,12]⟩,⟨EFLM36Tree.T136.g1098,[11,10,0,4,5,2,3,7,6,9,8,1,12]⟩,⟨EFLM36Tree.T145.g1173,[10,0,11,3,4,5,7,6,2,9,1,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [72,72,68,68,67,64,64,0] [1,1,1,1,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N186

namespace EFLM36Bulk.D001N187
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1180,[10,11,2,3,4,6,5,9,7,8,1,0,12]⟩,⟨EFLM36Tree.T146.g1180,[10,11,2,3,4,5,6,9,7,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1179,[2,11,10,7,9,6,3,4,5,0,1,8,12]⟩,⟨EFLM36Tree.T136.g1098,[10,11,0,3,2,4,5,7,6,8,9,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,11,10,7,9,6,5,4,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,11,0,4,1,5,2,6,7,8,9,3,12]⟩,⟨EFLM36Tree.T146.g1180,[2,11,10,7,9,5,6,4,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,11,0,4,1,2,5,6,7,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1168,[10,0,11,3,1,5,7,6,4,8,9,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,69,68,66,64,64,0] [1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N187

namespace EFLM36Bulk.D001N188
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T136.g1098,[10,0,11,3,2,7,6,4,5,8,1,9,12]⟩,⟨EFLM36Tree.T146.g1180,[10,2,11,3,4,9,7,6,5,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,10,11,7,9,4,3,6,5,0,8,1,12]⟩,⟨EFLM36Tree.T146.g1180,[10,2,11,3,4,9,7,5,6,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,10,11,7,9,4,3,5,6,0,8,1,12]⟩,⟨EFLM36Tree.T144.g1168,[10,11,0,3,1,6,4,5,7,8,9,2,12]⟩,⟨EFLM36Tree.T146.g1179,[2,10,11,7,9,4,5,6,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,0,11,4,1,6,7,2,5,8,9,3,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,68,68,66,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N188

namespace EFLM36Bulk.D002N244
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g778,[8,10,3,9,1,2,5,7,0,4,6,11,12]⟩,⟨EFLM36Tree.T096.g777,[8,10,3,9,1,2,4,7,0,5,6,11,12]⟩,⟨EFLM36Tree.T109.g881,[8,3,10,9,4,1,7,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[8,10,3,9,4,1,6,7,5,2,0,11,12]⟩,⟨EFLM36Tree.T097.g790,[8,10,3,9,1,0,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T108.g880,[8,3,10,9,4,1,7,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[9,1,10,8,4,0,6,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T108.g880,[8,10,3,9,4,1,5,7,2,6,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[9,10,1,8,4,0,5,6,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,68,66,66,65,0,0] [1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N244

namespace EFLM36Bulk.D002N245
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T109.g881,[8,3,10,9,1,4,7,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[8,10,3,9,1,4,6,7,5,2,0,11,12]⟩,⟨EFLM36Tree.T097.g790,[8,10,3,9,0,1,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T109.g885,[8,10,3,9,1,2,4,7,5,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[9,3,10,8,5,2,7,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[9,10,3,8,5,2,6,7,1,4,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,72,68,67,66,64,0,0] [1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N245

namespace EFLM36Bulk.D002N246
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T108.g880,[8,3,10,9,1,4,7,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[9,1,10,8,0,4,6,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T109.g881,[9,3,10,8,2,5,7,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g778,[9,10,3,8,4,0,5,7,1,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,72,69,66,66,64,0,0] [1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N246

namespace EFLM36Bulk.D002N247
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T108.g880,[8,10,3,9,1,4,5,7,2,6,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[9,10,1,8,0,4,5,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T109.g881,[9,10,3,8,2,5,6,7,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g778,[9,10,3,8,0,4,5,7,1,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,68,66,66,64,0,0] [1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N247

namespace EFLM36Bulk.D002N248
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T108.g877,[8,10,3,9,1,5,4,7,2,6,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[9,3,10,8,2,6,7,5,1,4,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[9,10,3,8,2,6,5,7,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g777,[9,10,3,8,0,5,4,7,1,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,68,66,66,64,0,0] [0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N248
