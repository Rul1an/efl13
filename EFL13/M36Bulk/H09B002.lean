module
public import EFL13.M36Bulk.H08B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T139
public import EFL13.M36Tree.T140
public import EFL13.M36Tree.T141
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
@[expose] public section

namespace EFLM36Bulk.D001N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g1000,[10,9,11,1,2,3,6,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,1,2,6,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,1,3,0,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,1,6,2,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,1,0,6,3,4,5,2,7,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,40,38,38,36,35,32,0] [1,1,1,0,0,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N030

namespace EFLM36Bulk.D001N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g1000,[10,9,11,6,2,3,1,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,6,2,1,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,1,3,0,6,4,5,7,2,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,6,1,2,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,1,0,6,3,4,5,7,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,38,38,37,34,32,0] [1,1,1,0,0,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N031

namespace EFLM36Bulk.D001N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g999,[10,9,11,1,7,2,3,4,5,0,6,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,0,6,3,1,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,0,6,3,1,4,5,7,2,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,0,6,1,3,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,0,6,1,3,4,5,7,2,8,12]⟩,⟨EFLM36Tree.T121.g981,[10,9,11,0,6,1,7,4,5,2,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,38,38,36,34,32,0] [0,1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N032

namespace EFLM36Bulk.D001N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,40,38,36,36,34,32,0] [1,1,1,0,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N037.done,EFLM36Bulk.D001N038.done,EFLM36Bulk.D001N039.done,EFLM36Bulk.D001N040.done,True.intro⟩
end EFLM36Bulk.D001N036

namespace EFLM36Bulk.D001N091
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T140.g1130,[9,11,10,3,4,0,6,7,5,1,2,8,12]⟩,⟨EFLM36Tree.T139.g1128,[9,11,10,3,4,0,2,7,5,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1129,[9,11,10,3,4,0,5,7,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1130,[9,11,10,3,0,4,6,7,5,1,2,8,12]⟩,⟨EFLM36Tree.T139.g1128,[9,11,10,3,0,4,2,7,5,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,3,0,1,4,7,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,3,0,1,7,4,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1132,[9,11,10,3,0,1,2,7,5,6,4,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,3,0,1,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,3,0,1,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1129,[9,11,10,3,0,4,5,7,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,3,1,0,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,3,1,0,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,3,0,1,5,6,4,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,3,0,1,5,6,2,7,4,8,12]⟩,⟨EFLM36Tree.T139.g1127,[9,11,10,3,0,5,4,7,2,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1127,[9,11,10,3,0,5,7,4,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1135,[10,11,9,4,2,7,5,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1126,[9,11,10,3,0,5,2,7,4,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1126,[9,11,10,3,0,5,2,7,1,6,4,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,40,36,36,34,34,34,33,0] [1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N091

namespace EFLM36Bulk.D001N092
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T140.g1130,[9,11,10,0,3,4,6,7,5,1,2,8,12]⟩,⟨EFLM36Tree.T139.g1128,[9,11,10,0,3,4,2,7,5,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,0,3,1,4,7,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,0,3,1,7,4,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1132,[9,11,10,0,3,1,2,7,5,6,4,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,0,3,1,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,0,3,1,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,0,1,3,4,7,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1134,[9,11,10,0,1,3,7,4,5,6,2,8,12]⟩,⟨EFLM36Tree.T140.g1132,[9,11,10,0,1,3,2,7,5,6,4,8,12]⟩,⟨EFLM36Tree.T141.g1137,[9,11,10,0,1,2,3,4,5,6,7,8,12]⟩,⟨EFLM36Tree.T140.g1134,[10,11,9,5,6,2,7,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,0,1,3,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,0,1,3,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1134,[10,11,9,5,2,6,7,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1130,[10,11,9,5,1,2,6,7,0,3,4,8,12]⟩,⟨EFLM36Tree.T140.g1131,[9,11,10,1,0,5,3,4,6,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1133,[10,11,9,5,2,7,4,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1133,[10,11,9,5,2,7,6,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1128,[10,11,9,5,1,6,2,7,0,3,4,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,40,36,36,35,34,34,32,0] [1,1,1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N092

namespace EFLM36Bulk.D001N093
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T140.g1129,[9,11,10,0,3,4,5,7,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,1,3,0,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,1,3,0,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,0,3,1,5,6,4,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,0,3,1,5,6,2,7,4,8,12]⟩,⟨EFLM36Tree.T140.g1133,[9,11,10,1,0,3,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1136,[9,11,10,1,0,3,6,7,5,2,4,8,12]⟩,⟨EFLM36Tree.T140.g1134,[10,11,9,2,5,6,7,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1130,[10,11,9,1,5,2,6,7,0,3,4,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,0,1,3,5,6,4,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1135,[9,11,10,0,1,3,5,6,2,7,4,8,12]⟩,⟨EFLM36Tree.T140.g1130,[10,11,9,1,2,5,6,7,0,3,4,8,12]⟩,⟨EFLM36Tree.T139.g1127,[10,11,9,2,1,6,7,4,3,0,5,8,12]⟩,⟨EFLM36Tree.T139.g1127,[10,11,9,2,1,6,7,4,0,5,3,8,12]⟩,⟨EFLM36Tree.T140.g1129,[10,11,9,2,1,6,7,5,0,3,4,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,36,34,34,34,32,0] [1,1,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N093

namespace EFLM36Bulk.D001N094
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T139.g1127,[9,11,10,0,5,3,4,7,2,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1127,[9,11,10,0,5,3,7,4,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1135,[10,11,9,2,7,4,5,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1126,[9,11,10,0,5,3,2,7,4,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1126,[9,11,10,0,5,3,2,7,1,6,4,8,12]⟩,⟨EFLM36Tree.T140.g1131,[9,11,10,0,5,1,3,4,6,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1133,[10,11,9,2,7,5,4,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1133,[10,11,9,2,7,5,6,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1128,[10,11,9,1,6,5,2,7,0,3,4,8,12]⟩,⟨EFLM36Tree.T139.g1127,[10,11,9,1,6,2,7,4,3,0,5,8,12]⟩,⟨EFLM36Tree.T139.g1127,[10,11,9,1,6,2,7,4,0,5,3,8,12]⟩,⟨EFLM36Tree.T140.g1129,[10,11,9,1,6,2,7,5,0,3,4,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,36,34,34,34,32,0] [0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N094

namespace EFLM36Bulk.D001N096
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,38,36,34,34,33,32,0] [1,1,0,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N097.done,EFLM36Bulk.D001N098.done,EFLM36Bulk.D001N099.done,EFLM36Bulk.D001N100.done,EFLM36Bulk.D001N101.done,True.intro⟩
end EFLM36Bulk.D001N096

namespace EFLM36Bulk.D001N102
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1053,[10,11,9,6,2,3,5,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T130.g1053,[10,11,9,6,3,2,5,4,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1160,[10,11,9,6,5,3,4,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T130.g1051,[10,11,9,6,3,4,5,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1159,[10,11,9,6,3,7,4,5,1,2,8,0,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,6,5,2,4,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1159,[10,11,9,6,7,3,4,5,1,2,8,0,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,6,2,5,4,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1152,[10,11,9,6,2,7,4,5,1,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,40,38,36,35,34,32,32,0] [1,1,0,1,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N102

namespace EFLM36Bulk.D001N103
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1043,[10,11,9,0,2,4,5,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1043,[10,11,9,0,2,4,5,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1150,[10,11,9,2,5,3,4,7,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1048,[10,11,9,0,3,4,5,6,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,2,5,6,4,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1154,[10,11,9,2,6,5,4,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1146,[10,11,9,2,1,6,4,7,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,38,37,34,34,32,32,0] [1,1,0,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N103

namespace EFLM36Bulk.D001N104
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1041,[10,11,9,0,6,2,5,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1041,[10,11,9,0,6,2,5,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T142.g1149,[10,11,9,2,7,3,4,5,1,6,8,0,12]⟩,⟨EFLM36Tree.T129.g1046,[10,11,9,0,6,3,5,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1153,[10,11,9,2,7,5,4,6,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1152,[10,11,9,2,7,6,4,5,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1146,[10,11,9,1,6,2,4,7,5,3,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,38,36,34,34,32,32,0] [0,1,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N104
