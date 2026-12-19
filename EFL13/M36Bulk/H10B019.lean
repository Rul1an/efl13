module
public import EFL13.M36Bulk.H09B008
public import EFL13.M36Bulk.H09B009
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N195
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g704,[8,10,7,9,2,0,4,6,3,5,1,11,12]⟩,⟨EFLM36Tree.T086.g703,[8,10,7,9,2,0,4,5,3,1,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[8,7,10,9,4,0,2,3,6,5,1,11,12]⟩,⟨EFLM36Tree.T085.g695,[8,7,10,9,4,0,2,3,5,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[10,6,8,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T085.g689,[7,10,8,9,2,3,5,6,4,0,1,11,12]⟩,⟨EFLM36Tree.T084.g686,[7,10,8,9,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T086.g704,[7,10,8,9,2,3,4,6,0,1,5,11,12]⟩,⟨EFLM36Tree.T086.g703,[7,10,8,9,2,3,4,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T076.g617,[6,10,8,9,0,1,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T075.g614,[8,6,10,9,5,4,0,1,3,2,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [32,21,20,18,18,17,16,16,0,0] [4,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N195

namespace EFLM36Bulk.D002N196
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T084.g688,[7,10,8,9,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g612,[6,8,10,9,1,0,5,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [32,21,20,19,18,16,16,16,0,0] [4,0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N196

namespace EFLM36Bulk.D002N197
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g690,[7,10,8,9,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g615,[8,6,10,9,4,5,0,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [32,21,21,18,18,16,16,16,0,0] [4,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N197

namespace EFLM36Bulk.D002N198
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [33,20,20,18,18,17,16,16,0,0] [3,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false],[false,false,true,false,false,true,true,false,false],[false,false,true,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,false,false],[true,false,false,false,false,true,true,false,false],[true,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false],[true,false,true,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N199.done,EFLM36Bulk.D002N200.done,EFLM36Bulk.D002N201.done,EFLM36Bulk.D002N202.done,EFLM36Bulk.D002N203.done,EFLM36Bulk.D002N204.done,EFLM36Bulk.D002N205.done,EFLM36Bulk.D002N206.done,EFLM36Bulk.D002N207.done,EFLM36Bulk.D002N208.done,EFLM36Bulk.D002N209.done,EFLM36Bulk.D002N210.done,EFLM36Bulk.D002N211.done,True.intro⟩
end EFLM36Bulk.D002N198

namespace EFLM36Bulk.D002N212
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[8,0,10,9,1,2,4,7,5,6,3,11,12]⟩,⟨EFLM36Tree.T110.g893,[8,0,10,9,1,3,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[8,0,10,9,3,1,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[8,0,10,9,1,5,4,7,3,2,6,11,12]⟩,⟨EFLM36Tree.T095.g770,[8,6,10,9,3,4,2,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[8,6,10,9,3,0,2,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[8,6,10,9,0,3,2,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[8,6,10,9,0,5,2,1,3,4,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[6,8,10,9,2,1,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[6,8,10,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[8,6,10,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[8,0,10,9,4,1,5,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[8,7,10,9,4,1,3,2,5,6,0,11,12]⟩,⟨EFLM36Tree.T104.g845,[7,8,10,9,2,3,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[7,8,10,9,1,2,4,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [33,20,20,19,18,16,16,16,0,0] [3,1,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N212

namespace EFLM36Bulk.D002N213
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[0,8,10,9,4,7,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[0,8,10,9,4,7,1,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[0,8,10,9,4,7,3,1,5,2,6,11,12]⟩,⟨EFLM36Tree.T098.g793,[8,6,10,9,4,3,2,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[6,8,10,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[8,6,10,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[0,8,10,9,5,6,4,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g845,[8,7,10,9,4,1,2,3,5,6,0,11,12]⟩,⟨EFLM36Tree.T095.g770,[6,8,10,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[6,8,10,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[6,8,10,9,2,1,0,3,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[6,8,10,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[7,8,10,9,3,2,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[8,7,10,9,4,3,1,2,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [33,21,20,18,18,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N213

namespace EFLM36Bulk.D002N215
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g696,[8,10,7,9,4,0,6,2,3,5,1,11,12]⟩,⟨EFLM36Tree.T085.g695,[8,10,7,9,4,0,5,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[8,7,10,9,2,0,3,4,6,5,1,11,12]⟩,⟨EFLM36Tree.T086.g703,[8,7,10,9,2,0,3,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[10,8,6,9,5,3,4,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T086.g704,[7,8,10,9,2,3,0,4,6,5,1,11,12]⟩,⟨EFLM36Tree.T086.g703,[7,8,10,9,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[8,10,6,9,5,4,3,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T085.g689,[7,8,10,9,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T084.g686,[7,8,10,9,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g617,[6,8,10,9,0,1,4,5,3,2,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [32,22,20,18,17,17,16,16,0,0] [4,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N215

namespace EFLM36Bulk.D002N216
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[10,8,7,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T084.g688,[7,8,10,9,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g612,[6,10,8,9,1,0,5,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [32,22,20,19,17,16,16,16,0,0] [4,0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N216

namespace EFLM36Bulk.D002N217
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[8,10,7,9,4,2,6,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T084.g688,[8,7,10,9,2,4,3,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g612,[10,6,8,9,1,5,0,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [32,22,21,18,17,16,16,16,0,0] [4,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N217

namespace EFLM36Bulk.D002N218
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g687,[7,8,10,9,2,3,4,0,5,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [32,22,21,19,16,16,16,16,0,0] [4,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N218

namespace EFLM36Bulk.D002N219
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g892,[8,0,10,9,4,1,7,6,5,3,2,11,12]⟩,⟨EFLM36Tree.T110.g891,[0,8,10,9,4,7,1,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g891,[8,0,10,9,4,1,7,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T109.g887,[8,0,10,9,4,3,7,6,2,1,5,11,12]⟩,⟨EFLM36Tree.T099.g803,[6,8,10,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[6,8,10,9,2,1,0,4,5,3,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[8,6,10,9,2,0,1,4,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g852,[8,0,10,9,5,1,6,4,2,3,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[8,6,10,9,1,3,2,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[8,6,10,9,1,3,2,5,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[8,6,10,9,1,0,2,4,5,3,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[8,6,10,9,1,0,2,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[8,7,10,9,2,1,3,4,5,6,0,11,12]⟩,⟨EFLM36Tree.T095.g773,[6,8,10,9,1,2,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[6,8,10,9,1,2,3,5,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[6,8,10,9,1,2,0,4,5,3,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[6,8,10,9,1,2,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[7,8,10,9,2,3,1,4,5,6,0,11,12]⟩,⟨EFLM36Tree.T104.g841,[7,8,10,9,2,3,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T103.g837,[7,8,10,9,1,2,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [33,22,20,18,17,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N219

namespace EFLM36Bulk.D002N220
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[8,6,10,9,1,3,2,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[8,6,10,9,1,3,2,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[8,6,10,9,1,0,2,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[7,8,10,9,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [33,22,20,19,16,16,16,16,0,0] [3,0,1,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N220
