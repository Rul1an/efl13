module
public import EFL13.M36Bulk.H09B012
public import EFL13.M36Bulk.H09B013
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T078
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T094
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

namespace EFLM36Bulk.D002N292
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g780,[10,9,6,8,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,9,6,8,2,1,4,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,9,6,8,2,1,5,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g770,[10,9,6,8,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[10,9,7,8,3,2,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T103.g835,[10,9,8,7,4,3,1,2,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,21,19,18,18,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N292

namespace EFLM36Bulk.D002N294
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g769,[10,9,7,8,4,6,5,2,3,0,1,11,12]⟩,⟨EFLM36Tree.T095.g769,[10,9,7,8,4,5,6,2,3,0,1,11,12]⟩,⟨EFLM36Tree.T094.g766,[10,9,7,8,4,1,6,2,3,0,5,11,12]⟩,⟨EFLM36Tree.T078.g636,[10,9,7,8,5,0,1,2,3,4,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,8,9,7,4,2,5,3,1,6,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,8,9,7,4,2,1,3,6,5,0,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,8,9,7,5,2,0,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,7,9,8,4,2,3,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,7,9,8,4,2,3,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,8,9,7,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [36,22,18,18,17,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N294

namespace EFLM36Bulk.D002N295
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T094.g767,[10,8,7,9,4,2,1,3,0,6,5,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,8,7,9,4,2,5,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,8,7,9,5,2,0,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T090.g729,[10,7,8,9,4,2,3,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[10,7,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g637,[10,7,8,9,4,2,3,5,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [36,22,19,18,17,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N295

namespace EFLM36Bulk.D002N296
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[10,7,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,8,7,9,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,22,19,19,17,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N296

namespace EFLM36Bulk.D002N297
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g825,[10,9,8,1,4,2,3,0,5,6,7,11,12]⟩,⟨EFLM36Tree.T102.g826,[10,9,8,1,4,3,5,0,2,7,6,11,12]⟩,⟨EFLM36Tree.T102.g826,[10,9,8,1,4,5,3,0,2,7,6,11,12]⟩,⟨EFLM36Tree.T102.g825,[10,9,1,8,4,2,3,6,7,0,5,11,12]⟩,⟨EFLM36Tree.T099.g805,[10,9,8,1,4,0,5,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T108.g874,[10,9,8,0,3,2,6,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T105.g852,[10,9,8,0,4,2,3,5,1,6,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,9,6,8,4,3,5,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,9,8,6,4,3,5,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,9,6,8,4,5,3,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,9,8,6,4,5,3,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T099.g803,[10,9,6,8,4,0,5,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T104.g842,[10,9,7,8,4,5,1,2,3,0,6,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,9,8,0,4,5,3,2,1,6,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,9,8,0,4,5,3,1,2,6,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[10,9,8,6,4,2,3,0,5,1,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[10,9,8,0,4,5,1,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[10,9,8,6,4,2,5,0,3,1,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[10,9,8,7,4,3,5,2,1,0,6,11,12]⟩,⟨EFLM36Tree.T104.g843,[10,9,8,7,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [37,22,18,18,17,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N297

namespace EFLM36Bulk.D002N298
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g806,[10,9,6,8,4,2,3,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,9,0,8,4,5,3,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[10,9,6,8,4,2,5,1,0,3,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[10,9,0,8,4,5,1,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[10,9,7,8,4,3,5,2,1,0,6,11,12]⟩,⟨EFLM36Tree.T107.g865,[10,9,8,0,4,3,5,2,6,7,1,11,12]⟩,⟨EFLM36Tree.T103.g837,[10,9,7,8,4,2,3,1,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [37,22,19,18,17,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N298

namespace EFLM36Bulk.D002N299
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[10,9,7,8,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,22,19,19,16,16,16,16,0,0] [2,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N299

namespace EFLM36Bulk.D002N301
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,20,18,18,17,17,16,16,0,0] [3,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false],[false,false,false,true,true,true,false,false,false],[false,true,false,false,false,true,true,false,false],[false,true,false,true,false,true,false,false,false],[false,true,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false],[true,false,false,true,false,true,false,false,false],[true,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N302.done,EFLM36Bulk.D002N303.done,EFLM36Bulk.D002N304.done,EFLM36Bulk.D002N305.done,EFLM36Bulk.D002N306.done,EFLM36Bulk.D002N307.done,EFLM36Bulk.D002N308.done,EFLM36Bulk.D002N309.done,EFLM36Bulk.D002N310.done,EFLM36Bulk.D002N311.done,EFLM36Bulk.D002N312.done,EFLM36Bulk.D002N313.done,EFLM36Bulk.D002N314.done,True.intro⟩
end EFLM36Bulk.D002N301

namespace EFLM36Bulk.D002N315
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g892,[10,8,0,9,6,4,1,7,2,5,3,11,12]⟩,⟨EFLM36Tree.T109.g887,[10,8,0,9,6,4,3,7,2,1,5,11,12]⟩,⟨EFLM36Tree.T110.g891,[10,0,8,9,5,4,7,1,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g891,[10,8,0,9,5,4,1,7,3,2,6,11,12]⟩,⟨EFLM36Tree.T095.g773,[10,8,6,9,4,1,3,2,0,5,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[10,8,6,9,4,1,0,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[10,8,6,9,5,1,3,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[10,8,6,9,5,1,0,2,3,4,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[10,6,8,9,4,1,2,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[10,6,8,9,4,1,2,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[10,6,8,9,5,1,2,3,0,4,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[10,6,8,9,5,1,2,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g841,[10,7,8,9,5,2,3,4,1,0,6,11,12]⟩,⟨EFLM36Tree.T099.g803,[10,6,8,9,4,2,1,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,6,8,9,4,2,1,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[10,8,6,9,4,2,0,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g852,[10,8,0,9,4,5,1,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[10,8,7,9,4,2,1,3,5,6,0,11,12]⟩,⟨EFLM36Tree.T104.g848,[10,7,8,9,4,2,3,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g837,[10,7,8,9,4,1,2,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,20,19,18,17,16,16,16,0,0] [3,1,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N315

namespace EFLM36Bulk.D002N316
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g775,[10,6,8,9,4,1,2,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[10,6,8,9,4,1,2,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[10,6,8,9,5,1,2,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g842,[10,7,8,9,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,20,19,19,16,16,16,16,0,0] [3,1,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N316

namespace EFLM36Bulk.D002N317
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[10,8,0,9,4,1,2,7,5,6,3,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,8,0,9,4,1,3,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,8,0,9,4,3,1,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,8,0,9,4,1,5,7,3,2,6,11,12]⟩,⟨EFLM36Tree.T095.g770,[10,8,6,9,2,3,4,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,8,6,9,2,3,0,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,8,6,9,2,0,3,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[10,8,6,9,2,0,5,1,3,4,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[10,6,8,9,4,2,1,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,6,8,9,4,2,1,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,8,6,9,2,4,0,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[10,8,0,9,5,4,1,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[10,8,7,9,3,4,1,2,5,6,0,11,12]⟩,⟨EFLM36Tree.T104.g845,[10,7,8,9,4,2,3,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[10,7,8,9,4,1,2,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,21,18,18,17,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N317

namespace EFLM36Bulk.D002N318
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[10,8,6,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,8,6,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,8,6,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[10,7,8,9,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,21,19,18,16,16,16,16,0,0] [3,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N318
