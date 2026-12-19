module
public import EFL13.M36Bulk.H09B009
public import EFL13.M36Bulk.H09B010
public import EFL13.M36Bulk.H09B011
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N221
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[6,8,10,9,1,2,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[6,8,10,9,1,2,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[6,8,10,9,1,2,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[8,7,10,9,2,4,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [33,22,21,18,16,16,16,16,0,0] [3,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N221

namespace EFLM36Bulk.D002N224
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [34,20,20,18,17,17,16,16,0,0] [3,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false],[false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false],[false,false,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,false,false],[true,false,false,false,false,true,true,false,false],[true,false,false,true,false,true,false,false,false],[true,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N225.done,EFLM36Bulk.D002N226.done,EFLM36Bulk.D002N227.done,EFLM36Bulk.D002N228.done,EFLM36Bulk.D002N229.done,EFLM36Bulk.D002N230.done,EFLM36Bulk.D002N231.done,EFLM36Bulk.D002N232.done,EFLM36Bulk.D002N233.done,EFLM36Bulk.D002N234.done,EFLM36Bulk.D002N235.done,EFLM36Bulk.D002N236.done,EFLM36Bulk.D002N237.done,True.intro⟩
end EFLM36Bulk.D002N224

namespace EFLM36Bulk.D002N238
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[8,10,0,9,1,2,4,7,5,6,3,11,12]⟩,⟨EFLM36Tree.T110.g893,[8,10,0,9,1,3,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[8,10,0,9,3,1,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[8,10,0,9,1,5,4,7,3,2,6,11,12]⟩,⟨EFLM36Tree.T095.g770,[8,10,6,9,3,4,2,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[8,10,6,9,3,0,2,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[8,10,6,9,0,3,2,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[8,10,6,9,0,5,2,1,3,4,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[6,10,8,9,2,1,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[6,10,8,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[8,10,6,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[8,10,0,9,4,1,5,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[8,10,7,9,4,1,3,2,5,6,0,11,12]⟩,⟨EFLM36Tree.T104.g845,[7,10,8,9,2,3,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[7,10,8,9,1,2,4,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [34,20,20,19,17,16,16,16,0,0] [3,1,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N238

namespace EFLM36Bulk.D002N239
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g892,[8,10,0,9,4,1,6,7,5,2,3,11,12]⟩,⟨EFLM36Tree.T110.g891,[0,10,8,9,4,7,5,1,3,2,6,11,12]⟩,⟨EFLM36Tree.T109.g887,[8,10,0,9,4,3,6,7,2,1,5,11,12]⟩,⟨EFLM36Tree.T110.g891,[8,10,0,9,4,1,5,7,3,2,6,11,12]⟩,⟨EFLM36Tree.T095.g773,[8,10,6,9,1,3,4,2,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[8,10,6,9,1,3,5,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[8,10,6,9,1,0,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[8,10,6,9,1,0,5,2,3,4,7,11,12]⟩,⟨EFLM36Tree.T099.g803,[6,10,8,9,2,1,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[6,10,8,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[8,10,6,9,2,0,4,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g852,[8,10,0,9,5,1,4,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[8,10,7,9,2,1,4,3,5,6,0,11,12]⟩,⟨EFLM36Tree.T095.g773,[6,10,8,9,1,2,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[6,10,8,9,1,2,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[6,10,8,9,1,2,5,3,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[6,10,8,9,1,2,5,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g841,[7,10,8,9,2,3,5,4,1,0,6,11,12]⟩,⟨EFLM36Tree.T104.g848,[7,10,8,9,2,3,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g837,[7,10,8,9,1,2,4,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [34,21,20,18,17,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N239

namespace EFLM36Bulk.D002N240
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[8,10,6,9,1,3,2,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[8,10,6,9,1,3,2,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[8,10,6,9,1,0,2,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[7,10,8,9,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [34,21,20,19,16,16,16,16,0,0] [3,0,1,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N240

namespace EFLM36Bulk.D002N241
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g775,[6,10,8,9,1,2,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[6,10,8,9,1,2,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[6,10,8,9,1,2,5,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g842,[7,10,8,9,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [34,21,21,18,16,16,16,16,0,0] [3,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N241

namespace EFLM36Bulk.D002N242
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [35,20,20,18,17,16,16,16,0,0] [2,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N243.done,EFLM36Bulk.D002N249.done,EFLM36Bulk.D002N250.done,EFLM36Bulk.D002N251.done,EFLM36Bulk.D002N252.done,EFLM36Bulk.D002N253.done,EFLM36Bulk.D002N254.done,EFLM36Bulk.D002N255.done,True.intro⟩
end EFLM36Bulk.D002N242

namespace EFLM36Bulk.D002N256
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g791,[8,0,10,9,1,3,5,4,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g791,[8,0,10,9,1,3,5,2,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g882,[8,1,10,9,4,3,5,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g792,[8,0,10,9,1,2,5,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g886,[8,2,10,9,3,1,6,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g886,[8,2,10,9,1,3,6,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g882,[9,1,10,8,2,6,5,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g824,[8,0,10,9,4,2,5,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g872,[8,2,10,9,3,1,6,5,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g832,[8,0,10,9,3,4,5,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [35,20,20,19,16,16,16,16,0,0] [2,1,1,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N256

namespace EFLM36Bulk.D002N257
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[8,10,0,9,5,1,4,3,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[8,10,0,9,5,1,4,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[8,10,1,9,5,3,4,2,6,7,0,11,12]⟩,⟨EFLM36Tree.T097.g788,[8,10,0,9,5,1,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[8,10,1,9,5,3,6,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g883,[8,10,1,9,5,2,4,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[8,10,1,9,5,2,6,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[8,0,10,9,4,2,5,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[8,1,10,9,3,2,5,6,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[8,10,0,9,5,4,3,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[8,10,1,9,5,3,6,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[9,0,10,8,4,3,5,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,21,20,18,16,16,16,16,0,0] [2,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N257

namespace EFLM36Bulk.D002N259
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[0,10,8,9,4,7,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[0,10,8,9,4,7,1,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[0,10,8,9,4,7,3,1,5,2,6,11,12]⟩,⟨EFLM36Tree.T098.g793,[8,10,6,9,4,3,2,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[6,10,8,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[8,10,6,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[0,10,8,9,5,6,4,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g845,[8,10,7,9,4,1,2,3,5,6,0,11,12]⟩,⟨EFLM36Tree.T095.g770,[6,10,8,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[6,10,8,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[6,10,8,9,2,1,0,3,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[6,10,8,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[7,10,8,9,3,2,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[8,10,7,9,4,3,1,2,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [34,22,20,17,17,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N259

namespace EFLM36Bulk.D002N260
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[6,10,8,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[6,10,8,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[6,10,8,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[8,10,7,9,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [34,22,21,17,16,16,16,16,0,0] [3,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N260

namespace EFLM36Bulk.D002N261
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[8,0,10,9,5,1,4,3,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[8,0,10,9,5,1,4,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[8,1,10,9,5,3,4,2,6,7,0,11,12]⟩,⟨EFLM36Tree.T097.g788,[8,0,10,9,5,1,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[8,1,10,9,5,3,6,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g883,[8,1,10,9,5,2,4,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[8,1,10,9,5,2,6,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[8,10,0,9,4,2,5,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[8,10,1,9,3,2,5,6,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[8,0,10,9,5,4,3,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[8,1,10,9,5,3,6,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[9,10,0,8,4,3,5,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [35,22,20,17,16,16,16,16,0,0] [2,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N261
