module
public import EFL13.M36Bulk.H09B011
public import EFL13.M36Bulk.H09B012
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T078
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T094
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N262
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[8,10,0,9,4,5,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[8,10,1,9,3,5,2,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [35,22,21,16,16,16,16,16,0,0] [2,0,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N262

namespace EFLM36Bulk.D002N265
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g724,[10,9,7,8,6,1,0,5,2,3,4,11,12]⟩,⟨EFLM36Tree.T089.g727,[10,9,8,7,5,4,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[10,9,8,7,6,4,1,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[10,8,9,7,6,2,3,0,4,1,5,11,12]⟩,⟨EFLM36Tree.T089.g727,[10,8,9,7,5,2,3,0,4,1,6,11,12]⟩,⟨EFLM36Tree.T089.g724,[10,7,9,8,6,2,3,4,1,0,5,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,9,8,7,4,5,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,9,8,7,4,1,6,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T090.g729,[10,8,9,7,4,2,0,1,3,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[10,8,9,7,4,2,0,5,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,8,9,7,4,2,3,0,5,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [36,20,18,18,18,17,17,17,0,0] [3,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N265

namespace EFLM36Bulk.D002N266
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g727,[10,9,7,8,5,4,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[10,9,7,8,6,4,1,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T094.g768,[10,7,9,8,6,3,2,0,4,5,1,11,12]⟩,⟨EFLM36Tree.T094.g768,[10,7,8,9,6,2,3,0,4,1,5,11,12]⟩,⟨EFLM36Tree.T094.g768,[10,8,7,9,6,2,4,1,3,0,5,11,12]⟩,⟨EFLM36Tree.T078.g634,[10,9,7,8,1,4,5,0,2,3,6,11,12]⟩,⟨EFLM36Tree.T089.g727,[10,7,9,8,5,4,2,3,1,6,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[10,7,9,8,6,4,2,3,1,5,0,11,12]⟩,⟨EFLM36Tree.T078.g634,[10,7,9,8,1,4,2,3,5,0,6,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,9,7,8,4,3,6,5,2,0,1,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,9,7,8,4,3,5,6,2,0,1,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,9,7,8,4,3,1,6,2,0,5,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,9,7,8,5,4,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,7,9,8,4,3,2,0,1,6,5,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,7,9,8,4,3,2,0,5,6,1,11,12]⟩,⟨EFLM36Tree.T078.g637,[10,8,9,7,4,5,2,0,3,1,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,7,9,8,5,4,2,3,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [36,20,19,18,18,17,17,16,0,0] [3,1,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N266

namespace EFLM36Bulk.D002N267
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g728,[10,8,7,9,6,2,3,0,4,1,5,11,12]⟩,⟨EFLM36Tree.T089.g727,[10,8,7,9,5,2,3,0,4,1,6,11,12]⟩,⟨EFLM36Tree.T089.g728,[10,7,8,9,6,2,3,4,0,1,5,11,12]⟩,⟨EFLM36Tree.T089.g727,[10,7,8,9,5,2,3,4,0,1,6,11,12]⟩,⟨EFLM36Tree.T078.g634,[10,7,8,9,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T095.g769,[10,7,8,9,4,2,3,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T094.g766,[10,7,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,9,7,8,5,3,4,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,7,9,8,5,3,4,2,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [36,20,19,19,18,17,16,16,0,0] [3,1,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N267

namespace EFLM36Bulk.D002N268
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g724,[10,7,8,9,6,2,3,4,1,0,5,11,12]⟩,⟨EFLM36Tree.T078.g636,[10,7,8,9,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,20,19,19,19,16,16,16,0,0] [3,1,0,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N268

namespace EFLM36Bulk.D002N269
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[10,9,7,8,4,5,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[10,9,7,8,4,1,6,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,9,8,7,4,3,5,6,2,1,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,9,8,7,4,3,6,5,2,1,0,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,9,8,7,4,3,1,6,2,5,0,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,9,8,7,5,4,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T094.g766,[10,7,9,8,4,2,3,0,1,6,5,11,12]⟩,⟨EFLM36Tree.T095.g769,[10,7,9,8,4,2,3,0,5,6,1,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,9,8,7,5,3,4,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T078.g636,[10,7,9,8,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [36,21,18,18,18,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N269

namespace EFLM36Bulk.D002N270
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T090.g729,[10,8,7,9,4,2,0,1,3,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[10,8,7,9,4,2,0,5,3,1,6,11,12]⟩,⟨EFLM36Tree.T094.g767,[10,7,8,9,4,2,3,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[10,7,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g637,[10,8,7,9,4,2,5,0,3,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[10,7,8,9,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [36,21,19,18,18,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N270

namespace EFLM36Bulk.D002N271
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[10,8,7,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[10,7,8,9,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [36,21,19,19,18,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N271

namespace EFLM36Bulk.D002N272
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [37,20,18,18,18,17,17,16,0,0] [2,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,false,false],[false,false,false,false,true,true,false,false,false],[false,true,false,false,false,false,true,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,false,false],[true,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N273.done,EFLM36Bulk.D002N274.done,EFLM36Bulk.D002N275.done,EFLM36Bulk.D002N276.done,EFLM36Bulk.D002N277.done,EFLM36Bulk.D002N278.done,EFLM36Bulk.D002N279.done,EFLM36Bulk.D002N280.done,True.intro⟩
end EFLM36Bulk.D002N272

namespace EFLM36Bulk.D002N281
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [37,20,19,18,18,17,16,16,0,0] [2,1,0,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,true,false,false,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N282.done,EFLM36Bulk.D002N283.done,EFLM36Bulk.D002N284.done,EFLM36Bulk.D002N285.done,EFLM36Bulk.D002N286.done,EFLM36Bulk.D002N287.done,EFLM36Bulk.D002N288.done,EFLM36Bulk.D002N289.done,True.intro⟩
end EFLM36Bulk.D002N281

namespace EFLM36Bulk.D002N290
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g781,[10,9,6,8,4,1,2,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[10,9,6,8,4,1,2,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[10,9,6,8,5,1,2,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[10,9,6,8,5,1,2,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g846,[10,9,7,8,5,2,3,4,1,0,6,11,12]⟩,⟨EFLM36Tree.T104.g845,[10,9,7,8,4,2,3,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T103.g835,[10,9,7,8,4,1,2,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,20,19,19,18,16,16,16,0,0] [2,1,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N290

namespace EFLM36Bulk.D002N291
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[10,9,0,8,4,5,6,3,7,1,2,11,12]⟩,⟨EFLM36Tree.T111.g897,[10,9,0,8,4,5,3,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,9,0,8,4,5,2,6,7,1,3,11,12]⟩,⟨EFLM36Tree.T111.g897,[10,9,0,8,4,3,5,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,9,0,8,4,3,2,6,7,1,5,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,9,0,8,4,2,6,5,7,1,3,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,9,0,8,4,2,6,3,7,1,5,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,9,6,8,2,3,4,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,9,6,8,2,3,5,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,9,6,8,2,4,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,9,6,8,2,5,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,9,6,8,2,0,5,4,1,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[10,9,0,8,5,4,2,3,6,1,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,9,6,8,2,4,3,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,9,8,6,4,2,3,5,0,1,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,9,6,8,2,4,5,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,9,8,6,4,2,5,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[10,9,8,6,4,2,0,5,3,1,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[10,9,8,7,4,3,5,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T104.g845,[10,9,8,7,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [37,21,18,18,18,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N291
