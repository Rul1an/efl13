module
public import EFL13.M36Bulk.H07B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T128
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
@[expose] public section

namespace EFLM36Bulk.D001N115
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T128.g1040,[10,11,9,5,0,6,2,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T128.g1040,[10,11,9,5,0,6,2,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1148,[9,11,10,4,1,6,5,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T129.g1045,[10,11,9,5,0,6,3,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1155,[10,11,9,4,2,7,5,6,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1155,[10,11,9,4,2,7,6,5,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1145,[10,11,9,4,1,6,2,7,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,68,68,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N115

namespace EFLM36Bulk.D001N124
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1041,[9,11,10,5,1,3,4,2,0,6,7,8,12]⟩,⟨EFLM36Tree.T129.g1041,[9,11,10,5,1,3,4,0,6,2,7,8,12]⟩,⟨EFLM36Tree.T129.g1041,[9,11,10,5,3,1,4,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T129.g1041,[9,11,10,5,3,1,4,0,6,2,8,7,12]⟩,⟨EFLM36Tree.T129.g1043,[9,11,10,5,1,3,6,0,4,2,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[9,11,10,5,1,3,6,0,2,4,7,8,12]⟩,⟨EFLM36Tree.T142.g1146,[9,11,10,4,5,3,7,2,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1046,[9,11,10,5,1,2,4,3,0,6,7,8,12]⟩,⟨EFLM36Tree.T129.g1046,[9,11,10,5,1,2,4,0,6,3,7,8,12]⟩,⟨EFLM36Tree.T129.g1048,[9,11,10,5,1,2,6,0,3,4,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[9,11,10,5,1,0,4,6,3,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[9,11,10,5,1,0,4,6,2,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1152,[9,11,10,4,3,1,5,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T130.g1051,[9,11,10,5,1,0,2,6,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1154,[9,11,10,4,3,1,7,6,2,5,8,0,12]⟩,⟨EFLM36Tree.T130.g1054,[9,11,10,5,1,0,6,3,4,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[9,11,10,5,1,0,6,3,2,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[9,11,10,4,3,1,6,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T130.g1054,[9,11,10,5,1,0,6,2,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[9,11,10,4,3,1,6,2,7,5,8,0,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,68,68,68,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N124

namespace EFLM36Bulk.D001N125
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1053,[9,11,10,5,0,1,4,6,3,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[9,11,10,5,0,1,4,6,2,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1152,[9,11,10,4,1,3,5,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T130.g1051,[9,11,10,5,0,1,2,6,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1154,[9,11,10,4,1,3,7,6,2,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1159,[9,11,10,4,1,2,5,6,7,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1160,[9,11,10,4,1,2,7,6,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,72,69,68,68,64,64,0] [1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N125

namespace EFLM36Bulk.D001N126
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1054,[9,11,10,5,0,1,6,3,4,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[9,11,10,5,0,1,6,3,2,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[9,11,10,4,1,3,6,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T130.g1054,[9,11,10,5,0,1,6,2,3,4,7,8,12]⟩,⟨EFLM36Tree.T143.g1153,[9,11,10,4,1,3,6,2,7,5,8,0,12]⟩,⟨EFLM36Tree.T143.g1160,[9,11,10,4,2,1,7,6,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,68,68,68,64,64,0] [1,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N126

namespace EFLM36Bulk.D001N127
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1049,[9,11,10,5,0,6,4,1,2,3,8,7,12]⟩,⟨EFLM36Tree.T130.g1049,[9,11,10,5,0,6,4,1,3,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[9,11,10,4,1,6,5,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T130.g1049,[9,11,10,5,0,6,4,3,1,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1149,[9,11,10,4,1,6,5,2,7,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1150,[9,11,10,4,1,6,7,2,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,68,68,68,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N127

namespace EFLM36Bulk.D001N143
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T128.g1040,[11,9,10,2,4,5,3,1,0,6,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[11,10,9,2,4,5,3,6,0,1,7,8,12]⟩,⟨EFLM36Tree.T128.g1040,[11,9,10,2,4,5,1,3,0,6,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[11,9,10,2,4,5,1,0,6,3,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[11,10,9,2,4,5,6,3,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[11,9,10,2,4,5,0,1,6,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1158,[11,9,10,5,3,4,1,2,6,7,0,8,12]⟩,⟨EFLM36Tree.T128.g1040,[11,10,9,2,4,5,0,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T128.g1040,[11,10,9,2,4,5,0,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1148,[11,9,10,5,3,4,1,6,2,7,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false]] 8 [76,72,72,68,68,66,65,0] [0,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N143

namespace EFLM36Bulk.D001N144
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1045,[11,9,10,3,4,5,1,2,0,6,8,7,12]⟩,⟨EFLM36Tree.T130.g1052,[11,9,10,3,4,5,1,0,6,2,8,7,12]⟩,⟨EFLM36Tree.T130.g1052,[11,9,10,3,4,5,0,1,6,2,8,7,12]⟩,⟨EFLM36Tree.T129.g1045,[11,10,9,3,4,5,0,6,1,2,8,7,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false]] 8 [76,72,72,68,68,67,64,0] [0,1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N144

namespace EFLM36Bulk.D001N145
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1047,[11,9,10,4,6,5,1,2,0,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1042,[11,9,10,4,6,5,1,3,0,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,9,10,5,7,4,3,1,2,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1042,[11,9,10,4,6,5,3,1,0,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,9,10,5,7,4,1,3,2,6,0,8,12]⟩,⟨EFLM36Tree.T143.g1155,[11,10,9,5,6,4,2,7,1,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false]] 8 [76,72,72,69,68,66,64,0] [0,1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N145

namespace EFLM36Bulk.D001N146
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1042,[11,10,9,4,6,5,0,2,1,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1042,[11,10,9,4,6,5,0,2,3,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1155,[11,9,10,5,6,4,1,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T129.g1047,[11,10,9,4,6,5,0,3,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,10,9,5,7,4,2,6,1,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false]] 8 [76,73,72,68,68,66,64,0] [0,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N146

namespace EFLM36Bulk.D001N154
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,72,68,68,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N155.done,EFLM36Bulk.D001N156.done,EFLM36Bulk.D001N157.done,EFLM36Bulk.D001N158.done,True.intro⟩
end EFLM36Bulk.D001N154

namespace EFLM36Bulk.D001N159
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1054,[11,10,9,5,6,2,3,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1054,[11,10,9,5,6,3,2,4,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1160,[11,10,9,4,7,5,3,6,2,1,0,8,12]⟩,⟨EFLM36Tree.T130.g1054,[11,10,9,5,6,3,4,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1160,[11,10,9,4,7,5,6,3,2,1,0,8,12]⟩,⟨EFLM36Tree.T143.g1153,[11,10,9,4,6,5,2,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1160,[11,10,9,4,7,6,5,3,2,1,0,8,12]⟩,⟨EFLM36Tree.T143.g1153,[11,10,9,4,6,2,7,5,1,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,72,69,68,64,64,0] [1,1,1,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N159

namespace EFLM36Bulk.D001N160
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1043,[11,10,9,5,6,0,2,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[11,10,9,5,6,0,2,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1150,[11,10,9,4,7,2,5,3,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1048,[11,10,9,5,6,0,3,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1154,[11,10,9,4,7,2,5,6,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1154,[11,10,9,4,7,2,6,5,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1146,[11,10,9,4,7,2,1,6,5,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,72,68,68,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N160
