module
public import EFL13.M36Bulk.H08B005
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T144
public import EFL13.M36Tree.T145
public import EFL13.M36Tree.T146
@[expose] public section

namespace EFLM36Bulk.D001N179
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,36,36,34,34,33,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N180.done,EFLM36Bulk.D001N186.done,EFLM36Bulk.D001N187.done,EFLM36Bulk.D001N188.done,True.intro⟩
end EFLM36Bulk.D001N179

namespace EFLM36Bulk.D001N189
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1180,[10,11,2,4,3,6,5,9,7,8,1,0,12]⟩,⟨EFLM36Tree.T146.g1180,[10,11,2,4,3,5,6,9,7,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1179,[2,11,10,9,7,6,3,4,5,0,1,8,12]⟩,⟨EFLM36Tree.T136.g1098,[10,11,0,2,3,4,5,7,6,8,9,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,11,10,9,7,6,5,4,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,11,0,1,4,5,2,6,7,8,9,3,12]⟩,⟨EFLM36Tree.T146.g1180,[2,11,10,9,7,5,6,4,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,11,0,1,4,2,5,6,7,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1168,[10,0,11,1,3,5,7,6,4,8,9,2,12]⟩,⟨EFLM36Tree.T135.g1093,[10,11,0,1,2,4,5,6,7,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1164,[10,11,2,3,4,1,6,8,9,0,5,7,12]⟩,⟨EFLM36Tree.T135.g1092,[0,10,11,7,6,1,4,2,5,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1166,[10,2,11,1,3,8,9,6,4,0,5,7,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,36,36,35,34,32,32,32,0] [1,1,1,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N189

namespace EFLM36Bulk.D001N190
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T136.g1098,[10,0,11,2,3,7,6,4,5,8,1,9,12]⟩,⟨EFLM36Tree.T146.g1180,[10,2,11,4,3,9,7,6,5,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,10,11,9,7,4,3,6,5,0,8,1,12]⟩,⟨EFLM36Tree.T146.g1180,[10,2,11,4,3,9,7,5,6,8,0,1,12]⟩,⟨EFLM36Tree.T146.g1180,[2,10,11,9,7,4,3,5,6,0,8,1,12]⟩,⟨EFLM36Tree.T144.g1168,[10,11,0,1,3,6,4,5,7,8,9,2,12]⟩,⟨EFLM36Tree.T146.g1179,[2,10,11,9,7,4,5,6,3,0,1,8,12]⟩,⟨EFLM36Tree.T135.g1092,[10,0,11,1,4,6,7,2,5,8,9,3,12]⟩,⟨EFLM36Tree.T135.g1092,[0,10,11,6,7,1,4,2,5,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1166,[10,11,2,1,3,6,4,8,9,0,5,7,12]⟩,⟨EFLM36Tree.T135.g1093,[10,0,11,1,2,6,7,4,5,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1164,[10,2,11,3,4,8,9,1,6,0,5,7,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,34,34,32,32,32,0] [1,0,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N190

namespace EFLM36Bulk.D001N191
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T145.g1173,[0,11,10,5,7,6,2,3,4,1,8,9,12]⟩,⟨EFLM36Tree.T145.g1174,[0,10,11,5,7,2,3,6,4,8,9,1,12]⟩,⟨EFLM36Tree.T145.g1174,[0,10,11,5,7,3,2,6,4,9,8,1,12]⟩,⟨EFLM36Tree.T145.g1174,[0,10,11,5,7,2,3,4,6,8,9,1,12]⟩,⟨EFLM36Tree.T145.g1174,[0,10,11,5,7,3,2,4,6,9,8,1,12]⟩,⟨EFLM36Tree.T144.g1167,[10,11,0,1,6,3,4,5,7,8,9,2,12]⟩,⟨EFLM36Tree.T145.g1173,[0,10,11,5,7,3,4,6,2,9,1,8,12]⟩,⟨EFLM36Tree.T144.g1168,[0,10,11,5,7,3,1,6,4,8,9,2,12]⟩,⟨EFLM36Tree.T144.g1168,[0,10,11,5,7,1,3,6,4,8,9,2,12]⟩,⟨EFLM36Tree.T144.g1164,[11,10,2,1,6,3,4,8,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1167,[10,0,11,1,6,5,7,3,4,8,9,2,12]⟩,⟨EFLM36Tree.T146.g1184,[10,11,0,2,6,3,7,4,8,1,5,9,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,34,34,32,32,32,0] [0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N191

namespace EFLM36Bulk.D002N077
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g892,[9,10,8,0,3,5,2,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[9,10,8,0,3,2,5,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g891,[9,10,8,0,3,2,6,5,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[9,10,8,0,5,3,2,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[9,10,8,0,5,2,3,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g891,[9,10,0,8,3,2,6,5,4,7,1,11,12]⟩,⟨EFLM36Tree.T110.g892,[9,10,8,0,2,3,5,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[9,10,8,0,2,5,3,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T109.g887,[9,10,8,0,2,1,5,6,4,3,7,11,12]⟩,⟨EFLM36Tree.T110.g891,[9,10,8,0,2,6,3,5,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g891,[9,10,0,8,2,6,3,5,4,7,1,11,12]⟩,⟨EFLM36Tree.T109.g887,[9,10,8,0,1,5,2,6,4,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,false,true,false,false]] 9 [40,40,40,36,35,34,33,0,0] [1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N077

namespace EFLM36Bulk.D002N078
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g776,[9,10,6,8,3,4,0,5,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[9,10,6,8,3,0,4,5,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[9,10,6,8,3,0,5,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[9,10,6,8,0,3,4,5,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[9,10,6,8,0,5,3,4,1,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,40,40,36,35,35,32,0,0] [1,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N078

namespace EFLM36Bulk.D002N079
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[9,10,8,0,3,5,6,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g889,[9,10,8,0,3,2,6,4,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g897,[9,10,8,0,5,3,6,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T111.g897,[9,10,8,0,5,6,3,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g893,[9,10,8,0,5,2,6,4,1,3,7,11,12]⟩,⟨EFLM36Tree.T110.g889,[9,10,8,0,2,6,3,4,1,5,7,11,12]⟩,⟨EFLM36Tree.T110.g893,[9,10,8,0,2,6,5,4,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,false,true,false,false]] 9 [40,40,40,37,34,34,33,0,0] [1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N079

namespace EFLM36Bulk.D002N080
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g785,[9,10,8,6,3,4,5,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[9,10,8,6,3,5,4,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[9,10,8,6,4,0,5,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[9,10,8,6,5,3,4,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[9,10,8,6,0,5,4,2,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [40,40,40,37,35,34,32,0,0] [1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N080

namespace EFLM36Bulk.D002N081
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g898,[9,10,8,0,4,3,5,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g890,[9,10,8,0,4,3,2,6,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g898,[9,10,8,0,4,5,3,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g896,[9,10,8,0,4,5,6,3,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g895,[9,10,8,0,4,5,2,6,1,3,7,11,12]⟩,⟨EFLM36Tree.T110.g890,[9,10,8,0,4,2,3,6,1,5,7,11,12]⟩,⟨EFLM36Tree.T110.g895,[9,10,8,0,4,2,5,6,1,3,7,11,12]⟩,⟨EFLM36Tree.T109.g888,[9,10,8,0,4,2,6,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T110.g894,[9,10,8,0,4,2,6,5,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,false,true,false,false]] 9 [41,40,40,36,34,34,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N081

namespace EFLM36Bulk.D002N082
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g787,[9,10,8,6,2,3,4,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[9,10,8,6,2,3,5,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[9,10,8,6,2,4,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[9,10,8,6,2,5,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[9,10,8,6,2,0,4,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[9,10,8,6,2,0,5,4,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,40,40,36,35,34,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N082

namespace EFLM36Bulk.D002N083
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g780,[9,10,8,6,1,3,4,2,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[9,10,8,6,1,4,5,2,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[9,10,8,6,1,5,4,2,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g770,[9,10,8,6,1,0,5,2,3,4,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [41,40,40,37,34,34,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N083

namespace EFLM36Bulk.D002N084
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g781,[9,10,8,6,1,2,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[9,10,8,6,1,2,4,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[9,10,8,6,1,2,5,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[9,10,8,6,1,2,0,5,3,4,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,41,40,36,34,34,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N084
