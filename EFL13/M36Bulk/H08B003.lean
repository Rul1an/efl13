module
public import EFL13.M36Bulk.H07B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T122
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T124
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
@[expose] public section

namespace EFLM36Bulk.D001N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T122.g991,[10,11,9,4,2,3,6,5,1,7,0,8,12]⟩,⟨EFLM36Tree.T124.g1001,[10,11,9,4,2,3,1,5,7,6,0,8,12]⟩,⟨EFLM36Tree.T122.g991,[10,11,9,4,2,6,3,5,1,7,0,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,2,6,1,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T124.g1001,[10,11,9,4,2,1,3,5,7,6,0,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,2,1,6,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,11,9,4,3,0,1,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T123.g996,[10,11,9,4,2,1,7,5,3,6,0,8,12]⟩,⟨EFLM36Tree.T123.g996,[10,11,9,4,2,1,7,5,6,3,0,8,12]⟩,⟨EFLM36Tree.T121.g979,[10,11,9,4,3,0,6,5,1,7,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,true,false]] 8 [80,80,76,72,72,68,65,0] [1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N037

namespace EFLM36Bulk.D001N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T122.g991,[10,11,9,4,6,2,3,5,1,7,0,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,6,2,1,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,6,1,2,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T123.g993,[10,11,9,4,6,1,7,5,2,3,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,76,72,72,69,64,0] [1,1,0,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N038

namespace EFLM36Bulk.D001N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T124.g1001,[10,11,9,4,1,2,3,5,7,6,0,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,1,2,6,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,11,9,4,0,3,1,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,11,9,4,1,6,2,5,7,3,0,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,11,9,4,0,1,3,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T121.g982,[10,11,9,4,1,0,6,5,7,3,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,76,73,72,68,64,0] [1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N039

namespace EFLM36Bulk.D001N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g996,[10,11,9,4,1,7,2,5,3,6,0,8,12]⟩,⟨EFLM36Tree.T123.g996,[10,11,9,4,1,7,2,5,6,3,0,8,12]⟩,⟨EFLM36Tree.T121.g979,[10,11,9,4,0,6,3,5,1,7,2,8,12]⟩,⟨EFLM36Tree.T123.g993,[10,11,9,4,1,7,6,5,2,3,0,8,12]⟩,⟨EFLM36Tree.T121.g982,[10,11,9,4,0,6,1,5,7,3,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,76,72,72,68,64,0] [0,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N040

namespace EFLM36Bulk.D001N097
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1049,[10,11,9,3,1,2,5,4,0,6,8,7,12]⟩,⟨EFLM36Tree.T130.g1054,[10,11,9,2,3,4,5,6,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1049,[10,11,9,1,3,2,5,4,0,6,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[10,11,9,3,2,4,5,6,0,1,8,7,12]⟩,⟨EFLM36Tree.T130.g1053,[10,11,9,2,3,6,5,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[10,11,9,3,2,6,5,4,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1160,[10,11,9,5,3,6,4,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T129.g1043,[10,11,9,2,4,0,5,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[10,11,9,2,4,0,5,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1150,[10,11,9,5,3,2,4,7,1,6,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false]] 8 [80,76,72,68,68,66,65,0] [1,0,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N097

namespace EFLM36Bulk.D001N098
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1049,[10,11,9,1,2,3,5,4,0,6,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[10,11,9,3,4,2,5,6,0,1,8,7,12]⟩,⟨EFLM36Tree.T130.g1051,[10,11,9,3,4,6,5,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T129.g1048,[10,11,9,3,4,0,5,6,1,2,8,7,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false]] 8 [80,76,72,68,68,67,64,0] [1,0,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N098

namespace EFLM36Bulk.D001N099
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1053,[10,11,9,2,6,3,5,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[10,11,9,3,6,2,5,4,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1160,[10,11,9,5,6,3,4,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T130.g1051,[10,11,9,3,6,4,5,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1159,[10,11,9,3,6,7,4,5,1,2,8,0,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,5,6,2,4,7,1,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false]] 8 [80,76,72,69,68,66,64,0] [1,0,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N099

namespace EFLM36Bulk.D001N100
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1043,[10,11,9,2,0,4,5,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[10,11,9,2,0,4,5,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1150,[10,11,9,5,2,3,4,7,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1048,[10,11,9,3,0,4,5,6,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,5,2,6,4,7,1,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false]] 8 [80,76,73,68,68,66,64,0] [1,0,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N100

namespace EFLM36Bulk.D001N101
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1041,[10,11,9,2,0,6,5,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1041,[10,11,9,2,0,6,5,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1149,[10,11,9,3,2,7,4,5,1,6,8,0,12]⟩,⟨EFLM36Tree.T129.g1046,[10,11,9,3,0,6,5,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1153,[10,11,9,5,2,7,4,6,1,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false]] 8 [81,76,72,68,68,66,64,0] [0,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N101

namespace EFLM36Bulk.D001N108
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,72,68,68,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N109.done,EFLM36Bulk.D001N110.done,EFLM36Bulk.D001N111.done,EFLM36Bulk.D001N112.done,True.intro⟩
end EFLM36Bulk.D001N108

namespace EFLM36Bulk.D001N113
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1052,[9,11,10,5,0,1,3,4,6,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[9,11,10,5,0,1,4,2,6,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1156,[9,11,10,4,1,3,5,7,6,2,8,0,12]⟩,⟨EFLM36Tree.T130.g1050,[9,11,10,5,0,1,2,4,6,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1156,[9,11,10,4,1,3,7,5,6,2,8,0,12]⟩,⟨EFLM36Tree.T142.g1151,[9,11,10,4,1,3,2,7,6,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1158,[9,11,10,4,1,2,5,3,6,7,0,8,12]⟩,⟨EFLM36Tree.T143.g1156,[10,11,9,4,6,2,7,5,1,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,72,72,69,68,64,64,0] [1,1,1,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N113

namespace EFLM36Bulk.D001N114
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1042,[10,11,9,5,0,2,6,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1042,[10,11,9,5,0,2,6,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1155,[9,11,10,4,1,3,6,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T129.g1047,[10,11,9,5,0,3,6,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1157,[9,11,10,4,1,3,6,7,2,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1156,[10,11,9,4,2,6,7,5,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1147,[10,11,9,4,1,2,6,7,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,68,68,64,64,0] [1,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N114
