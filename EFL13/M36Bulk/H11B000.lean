module
public import EFL13.M36Bulk.H10B000
public import EFL13.M36Bulk.H10B001
public import EFL13.M36Bulk.H10B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T113
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T119
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T149
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T151
public import EFL13.M36Tree.T152
public import EFL13.M36Tree.T154
public import EFL13.M36Tree.T159
public import EFL13.M36Tree.T160
public import EFL13.M36Tree.T161
@[expose] public section

namespace EFLM36Bulk.D000N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false]] 11 [10,10,10,10,9,9,9,9,8,8,8] [1,1,1,1,1,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N003.done,EFLM36Bulk.D000N045.done,EFLM36Bulk.D000N057.done,True.intro⟩
end EFLM36Bulk.D000N002

namespace EFLM36Bulk.D000N069
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false]] 11 [11,10,10,10,9,9,9,8,8,8,8] [0,1,1,1,1,1,1,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N070.done,True.intro⟩
end EFLM36Bulk.D000N069

namespace EFLM36Bulk.D000N087
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false]] 11 [11,11,10,10,9,9,8,8,8,8,8] [0,0,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N088.done,True.intro⟩
end EFLM36Bulk.D000N087

namespace EFLM36Bulk.D000N093
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T151.g1218,[11,12,4,5,6,3,7,10,0,2,8,9,1]⟩,⟨EFLM36Tree.T149.g1208,[11,12,4,5,6,2,3,9,10,1,0,7,8]⟩,⟨EFLM36Tree.T149.g1204,[11,12,4,5,6,3,7,10,0,1,8,9,2]⟩,⟨EFLM36Tree.T150.g1213,[11,12,4,5,6,2,3,10,0,7,8,9,1]⟩,⟨EFLM36Tree.T148.g1197,[11,12,4,5,6,0,7,1,8,9,2,3,10]⟩,⟨EFLM36Tree.T154.g1245,[11,12,3,4,5,2,8,0,6,9,1,7,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false]] 11 [11,11,11,10,9,8,8,8,8,8,8] [0,0,0,1,1,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N093

namespace EFLM36Bulk.D000N094
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T151.g1217,[11,12,3,4,5,6,0,8,7,1,10,9,2]⟩,⟨EFLM36Tree.T150.g1209,[11,12,3,4,5,6,1,9,10,2,0,7,8]⟩,⟨EFLM36Tree.T150.g1209,[11,12,3,4,5,6,0,7,8,1,9,10,2]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [11,11,11,11,8,8,8,8,8,8,8] [0,0,0,0,2,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N094

namespace EFLM36Bulk.D000N096
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [10,10,10,9,9,9,8,8,8,8,8] [1,1,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N097.done,EFLM36Bulk.D000N117.done,EFLM36Bulk.D000N121.done,True.intro⟩
end EFLM36Bulk.D000N096

namespace EFLM36Bulk.D000N125
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [11,10,10,9,9,8,8,8,8,8,8] [0,1,1,1,1,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N126.done,True.intro⟩
end EFLM36Bulk.D000N125

namespace EFLM36Bulk.D000N133
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T152.g1226,[11,12,5,6,3,4,9,10,1,2,7,8,0]⟩,⟨EFLM36Tree.T160.g1292,[12,11,4,5,7,3,1,10,9,2,0,6,8]⟩,⟨EFLM36Tree.T152.g1231,[11,12,5,6,3,4,9,10,2,0,7,8,1]⟩,⟨EFLM36Tree.T160.g1295,[11,12,4,5,3,7,10,1,0,6,8,9,2]⟩,⟨EFLM36Tree.T152.g1228,[11,12,5,6,3,4,10,0,7,8,1,2,9]⟩,⟨EFLM36Tree.T159.g1288,[11,12,4,5,2,3,10,0,6,8,1,7,9]⟩,⟨EFLM36Tree.T161.g1300,[11,12,4,5,1,7,0,8,6,2,10,9,3]⟩,⟨EFLM36Tree.T159.g1287,[11,12,4,5,1,7,2,9,10,3,0,6,8]⟩,⟨EFLM36Tree.T159.g1287,[11,12,4,5,1,7,0,6,8,2,9,10,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [11,11,10,9,8,8,8,8,8,8,8] [0,0,1,1,2,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N133

namespace EFLM36Bulk.D000N134
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T152.g1227,[11,12,4,5,6,0,7,8,1,2,9,10,3]⟩,⟨EFLM36Tree.T160.g1291,[11,12,3,4,5,1,7,9,10,2,0,6,8]⟩,⟨EFLM36Tree.T152.g1232,[11,12,4,5,6,0,7,8,1,2,9,10,3]⟩,⟨EFLM36Tree.T160.g1291,[11,12,3,4,5,0,6,8,1,7,9,10,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,8,8,8,8,8,8,8,8] [0,0,0,2,2,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N134

namespace EFLM36Bulk.D001N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false]] 11 [16,10,10,10,10,9,9,9,9,8,0] [4,1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,true,false],[false,false,false,false,true,true,true,true,false,false],[true,false,false,false,true,true,false,false,true,false],[true,false,false,false,true,true,true,false,false,false],[true,true,false,false,true,false,false,false,true,false],[true,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,true,false],[true,true,true,false,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N003.done,EFLM36Bulk.D001N004.done,EFLM36Bulk.D001N005.done,EFLM36Bulk.D001N006.done,EFLM36Bulk.D001N007.done,EFLM36Bulk.D001N008.done,EFLM36Bulk.D001N009.done,EFLM36Bulk.D001N010.done,EFLM36Bulk.D001N011.done,True.intro⟩
end EFLM36Bulk.D001N002

namespace EFLM36Bulk.D001N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false]] 11 [16,11,10,10,10,9,9,9,8,8,0] [4,0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,true,true,false],[false,false,false,false,true,true,true,true,false,false],[false,true,false,false,true,false,false,true,true,false],[false,true,false,false,true,true,false,true,false,false],[false,true,false,false,true,true,true,false,false,false],[false,true,true,false,false,false,false,true,true,false],[false,true,true,false,true,false,false,true,false,false],[false,true,true,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,true,false,false],[false,true,true,true,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N013.done,EFLM36Bulk.D001N014.done,EFLM36Bulk.D001N015.done,EFLM36Bulk.D001N016.done,EFLM36Bulk.D001N017.done,EFLM36Bulk.D001N018.done,EFLM36Bulk.D001N019.done,EFLM36Bulk.D001N020.done,EFLM36Bulk.D001N021.done,EFLM36Bulk.D001N022.done,True.intro⟩
end EFLM36Bulk.D001N012

namespace EFLM36Bulk.D001N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g965,[10,9,11,3,4,1,2,5,0,7,8,6,12]⟩,⟨EFLM36Tree.T119.g963,[10,9,11,3,4,1,6,5,0,7,2,8,12]⟩,⟨EFLM36Tree.T119.g963,[10,9,11,3,4,6,1,5,0,7,2,8,12]⟩,⟨EFLM36Tree.T119.g962,[10,9,11,3,4,1,7,5,0,6,2,8,12]⟩,⟨EFLM36Tree.T112.g912,[10,9,11,3,4,1,2,5,6,0,7,8,12]⟩,⟨EFLM36Tree.T113.g914,[10,9,11,3,4,1,0,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T113.g914,[10,9,11,3,4,0,1,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T112.g912,[11,9,10,5,6,0,7,3,4,1,2,8,12]⟩,⟨EFLM36Tree.T119.g965,[9,10,11,3,4,5,0,1,2,6,7,8,12]⟩,⟨EFLM36Tree.T119.g962,[9,10,11,3,4,5,0,1,7,6,2,8,12]⟩,⟨EFLM36Tree.T119.g963,[9,10,11,3,4,5,0,6,1,7,2,8,12]⟩,⟨EFLM36Tree.T113.g917,[9,10,11,3,4,5,1,6,2,0,7,8,12]⟩,⟨EFLM36Tree.T113.g918,[9,10,11,3,4,5,1,6,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g918,[10,9,11,3,4,6,0,5,1,7,2,8,12]⟩,⟨EFLM36Tree.T113.g920,[9,10,11,3,4,5,0,6,7,1,2,8,12]⟩,⟨EFLM36Tree.T114.g926,[10,9,11,2,3,6,1,4,5,7,8,0,12]⟩,⟨EFLM36Tree.T112.g912,[9,10,11,3,4,5,6,1,2,0,7,8,12]⟩,⟨EFLM36Tree.T113.g914,[9,10,11,3,4,5,6,1,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g914,[9,10,11,3,4,5,6,0,1,7,2,8,12]⟩,⟨EFLM36Tree.T112.g912,[9,11,10,5,6,3,4,0,7,1,2,8,12]⟩,⟨EFLM36Tree.T114.g926,[9,10,11,2,3,4,5,6,1,7,8,0,12]⟩,⟨EFLM36Tree.T114.g922,[9,10,11,1,2,3,4,5,6,0,7,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,true,false,false,false,false]] 11 [16,11,11,10,10,9,9,8,8,8,0] [4,0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N023
