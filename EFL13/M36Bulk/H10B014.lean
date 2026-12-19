module
public import EFL13.M36Bulk.H09B005
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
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
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N085
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[9,10,0,8,5,6,3,4,7,1,2,11,12]⟩,⟨EFLM36Tree.T111.g897,[9,10,0,8,5,3,6,4,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g893,[9,10,0,8,5,2,6,4,7,1,3,11,12]⟩,⟨EFLM36Tree.T111.g897,[9,10,0,8,3,5,6,4,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g889,[9,10,0,8,3,2,6,4,7,1,5,11,12]⟩,⟨EFLM36Tree.T110.g893,[9,10,0,8,2,6,5,4,7,1,3,11,12]⟩,⟨EFLM36Tree.T110.g889,[9,10,0,8,2,6,3,4,7,1,5,11,12]⟩,⟨EFLM36Tree.T097.g785,[9,10,6,8,3,4,5,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[9,10,6,8,3,5,4,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[9,10,6,8,4,0,5,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[9,10,6,8,5,3,4,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[9,10,6,8,0,5,4,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[9,10,0,8,4,2,3,5,6,1,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[9,10,6,8,4,3,5,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[9,10,8,6,2,3,5,4,0,1,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[9,10,6,8,4,5,3,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[9,10,8,6,2,5,3,4,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[9,10,8,6,2,0,5,4,3,1,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[9,10,8,7,3,5,1,4,2,0,6,11,12]⟩,⟨EFLM36Tree.T104.g845,[9,10,8,7,2,3,5,4,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,20,20,20,19,17,16,16,0,0] [2,1,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N085

namespace EFLM36Bulk.D002N086
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,21,20,20,18,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N087.done,EFLM36Bulk.D002N088.done,EFLM36Bulk.D002N089.done,EFLM36Bulk.D002N090.done,EFLM36Bulk.D002N091.done,EFLM36Bulk.D002N092.done,EFLM36Bulk.D002N093.done,EFLM36Bulk.D002N094.done,True.intro⟩
end EFLM36Bulk.D002N086

namespace EFLM36Bulk.D002N095
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g780,[9,10,6,8,1,3,4,2,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[9,10,6,8,1,4,5,2,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[9,10,6,8,1,5,4,2,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g770,[9,10,6,8,1,0,5,2,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[9,10,7,8,2,4,5,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T103.g835,[9,10,8,7,3,1,2,4,0,5,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [35,21,20,20,19,16,16,16,0,0] [2,0,1,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N095

namespace EFLM36Bulk.D002N096
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g781,[9,10,6,8,1,2,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[9,10,6,8,1,2,4,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[9,10,6,8,1,2,5,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[9,10,6,8,1,2,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g845,[9,10,7,8,2,3,5,4,1,0,6,11,12]⟩,⟨EFLM36Tree.T104.g846,[9,10,7,8,2,3,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T103.g835,[9,10,7,8,1,2,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,21,21,20,18,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N096

namespace EFLM36Bulk.D002N098
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g769,[9,10,7,8,4,6,5,2,3,0,1,11,12]⟩,⟨EFLM36Tree.T095.g769,[9,10,7,8,4,5,6,2,3,0,1,11,12]⟩,⟨EFLM36Tree.T094.g766,[9,10,7,8,4,1,6,2,3,0,5,11,12]⟩,⟨EFLM36Tree.T078.g636,[9,10,7,8,5,0,1,2,3,4,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[8,10,9,7,4,2,5,3,1,6,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[8,10,9,7,4,2,1,3,6,5,0,11,12]⟩,⟨EFLM36Tree.T078.g638,[8,10,9,7,5,2,0,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T089.g726,[7,10,9,8,4,2,3,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[7,10,9,8,4,2,3,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T078.g635,[8,10,9,7,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,22,20,20,17,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N098

namespace EFLM36Bulk.D002N099
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T094.g767,[8,10,7,9,4,2,1,3,0,6,5,11,12]⟩,⟨EFLM36Tree.T094.g765,[8,10,7,9,4,2,5,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[8,10,7,9,5,2,0,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T090.g729,[7,10,8,9,4,2,3,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[7,10,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g637,[7,10,8,9,4,2,3,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [34,22,21,20,17,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N099

namespace EFLM36Bulk.D002N100
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[7,10,8,9,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[8,10,7,9,5,2,3,4,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,22,21,21,17,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N100

namespace EFLM36Bulk.D002N101
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g825,[9,10,8,1,4,2,3,0,5,6,7,11,12]⟩,⟨EFLM36Tree.T102.g826,[9,10,8,1,4,3,5,0,2,7,6,11,12]⟩,⟨EFLM36Tree.T102.g826,[9,10,8,1,4,5,3,0,2,7,6,11,12]⟩,⟨EFLM36Tree.T102.g825,[9,10,1,8,4,2,3,6,7,0,5,11,12]⟩,⟨EFLM36Tree.T099.g805,[9,10,8,1,4,0,5,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T108.g874,[9,10,8,0,3,2,6,1,5,4,7,11,12]⟩,⟨EFLM36Tree.T105.g852,[9,10,8,0,4,2,3,5,1,6,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[9,10,6,8,4,3,5,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[9,10,8,6,4,3,5,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[9,10,6,8,4,5,3,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g821,[9,10,8,6,4,5,3,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T099.g803,[9,10,6,8,4,0,5,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T104.g842,[9,10,7,8,4,5,1,2,3,0,6,11,12]⟩,⟨EFLM36Tree.T105.g855,[9,10,8,0,4,5,3,2,1,6,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[9,10,8,0,4,5,3,1,2,6,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[9,10,8,6,4,2,3,0,5,1,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[9,10,8,0,4,5,1,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[9,10,8,6,4,2,5,0,3,1,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[9,10,8,7,4,3,5,2,1,0,6,11,12]⟩,⟨EFLM36Tree.T104.g843,[9,10,8,7,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,22,20,20,17,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N101

namespace EFLM36Bulk.D002N102
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g806,[9,10,6,8,4,2,3,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[9,10,0,8,4,5,3,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[9,10,6,8,4,2,5,1,0,3,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[9,10,0,8,4,5,1,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g848,[9,10,7,8,4,3,5,2,1,0,6,11,12]⟩,⟨EFLM36Tree.T107.g865,[9,10,8,0,4,3,5,2,6,7,1,11,12]⟩,⟨EFLM36Tree.T103.g837,[9,10,7,8,4,2,3,1,0,5,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [35,22,21,20,17,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N102

namespace EFLM36Bulk.D002N103
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[9,10,7,8,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,22,21,21,16,16,16,16,0,0] [2,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N103

namespace EFLM36Bulk.D002N106
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g563,[10,7,8,9,0,6,1,2,3,4,5,11,12]⟩,⟨EFLM36Tree.T072.g590,[10,8,7,9,5,6,1,4,0,2,3,11,12]⟩,⟨EFLM36Tree.T072.g590,[10,7,8,9,5,6,1,2,3,4,0,11,12]⟩,⟨EFLM36Tree.T072.g586,[10,8,7,9,4,5,1,0,6,2,3,11,12]⟩,⟨EFLM36Tree.T074.g607,[10,7,8,9,4,5,1,2,0,3,6,11,12]⟩,⟨EFLM36Tree.T072.g586,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,false,false,true,true,false,false]] 10 [32,20,20,19,18,18,17,17,0,0] [4,1,1,0,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N106

namespace EFLM36Bulk.D002N107
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g572,[10,7,8,9,5,6,1,2,3,4,0,11,12]⟩,⟨EFLM36Tree.T072.g591,[10,8,7,9,4,5,1,2,0,3,6,11,12]⟩,⟨EFLM36Tree.T072.g591,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,false,true,false,false,false]] 10 [32,20,20,19,19,18,17,16,0,0] [4,1,1,0,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N107
