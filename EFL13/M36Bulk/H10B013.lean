module
public import EFL13.M36Bulk.H09B004
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T077
public import EFL13.M36Tree.T078
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T087
public import EFL13.M36Tree.T088
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T093
public import EFL13.M36Tree.T094
public import EFL13.M36Tree.T095
@[expose] public section

namespace EFLM36Bulk.D002N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g718,[8,10,7,9,4,0,1,3,2,5,6,11,12]⟩,⟨EFLM36Tree.T086.g700,[8,10,7,9,4,0,5,3,2,1,6,11,12]⟩,⟨EFLM36Tree.T088.g719,[9,7,10,8,2,4,5,3,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g701,[9,7,10,8,2,4,1,3,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g623,[8,10,7,9,5,4,0,3,2,1,6,11,12]⟩,⟨EFLM36Tree.T076.g618,[9,7,10,8,2,4,5,3,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [33,22,20,20,19,17,16,16,0,0] [3,0,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N063

namespace EFLM36Bulk.D002N064
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T087.g711,[8,10,7,9,4,2,0,6,3,5,1,11,12]⟩,⟨EFLM36Tree.T087.g710,[8,10,7,9,4,2,0,5,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g723,[9,7,10,8,3,4,5,2,6,0,1,11,12]⟩,⟨EFLM36Tree.T087.g706,[9,7,10,8,3,4,1,2,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g628,[8,10,6,9,4,0,2,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T094.g763,[9,0,10,8,5,4,3,7,6,2,1,11,12]⟩,⟨EFLM36Tree.T093.g755,[9,0,10,8,5,4,3,7,2,1,6,11,12]⟩,⟨EFLM36Tree.T076.g624,[8,10,6,9,5,0,4,3,1,2,7,11,12]⟩,⟨EFLM36Tree.T077.g627,[9,6,10,8,1,5,4,0,3,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [33,22,21,20,18,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N064

namespace EFLM36Bulk.D002N065
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g715,[9,7,10,8,2,4,6,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g629,[9,7,10,8,2,5,4,3,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [33,22,21,20,19,16,16,16,0,0] [3,0,0,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N065

namespace EFLM36Bulk.D002N066
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g692,[8,10,7,9,4,2,3,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g632,[9,7,10,8,3,4,5,2,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [33,22,21,21,18,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N066

namespace EFLM36Bulk.D002N069
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g724,[9,10,7,8,1,0,5,6,2,3,4,11,12]⟩,⟨EFLM36Tree.T089.g724,[9,10,7,8,0,5,1,6,2,3,4,11,12]⟩,⟨EFLM36Tree.T089.g726,[9,10,8,7,5,1,6,4,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[9,10,8,7,1,6,5,4,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[9,10,8,7,4,5,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[9,10,8,7,4,1,5,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g727,[9,10,8,7,4,1,6,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T090.g729,[8,10,9,7,2,0,1,4,3,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[8,10,9,7,2,0,5,4,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g728,[8,10,9,7,2,3,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T089.g727,[8,10,9,7,2,3,0,5,4,1,6,11,12]⟩,⟨EFLM36Tree.T089.g726,[8,10,9,7,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T089.g724,[7,10,9,8,2,3,4,6,1,0,5,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [34,20,20,20,18,17,17,17,0,0] [3,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N069

namespace EFLM36Bulk.D002N070
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[9,10,7,8,5,1,6,4,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g726,[9,10,7,8,1,6,5,4,2,3,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[9,10,8,7,3,5,6,4,2,1,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[9,10,8,7,3,6,5,4,2,1,0,11,12]⟩,⟨EFLM36Tree.T094.g765,[9,10,8,7,3,1,6,4,2,5,0,11,12]⟩,⟨EFLM36Tree.T078.g635,[9,10,8,7,4,0,1,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T094.g766,[7,10,9,8,2,3,0,4,1,6,5,11,12]⟩,⟨EFLM36Tree.T095.g769,[7,10,9,8,2,3,0,4,5,6,1,11,12]⟩,⟨EFLM36Tree.T078.g638,[9,10,8,7,3,4,1,5,2,0,6,11,12]⟩,⟨EFLM36Tree.T078.g636,[7,10,9,8,2,3,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,20,20,20,19,17,17,16,0,0] [3,1,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N070

namespace EFLM36Bulk.D002N071
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g728,[9,10,7,8,4,5,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[9,10,7,8,4,1,5,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T089.g727,[9,10,7,8,4,1,6,5,2,3,0,11,12]⟩,⟨EFLM36Tree.T094.g767,[9,10,7,8,3,6,5,4,2,0,1,11,12]⟩,⟨EFLM36Tree.T094.g767,[9,10,7,8,3,5,6,4,2,0,1,11,12]⟩,⟨EFLM36Tree.T094.g765,[9,10,7,8,3,1,6,4,2,0,5,11,12]⟩,⟨EFLM36Tree.T078.g635,[9,10,7,8,4,0,1,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T094.g768,[7,10,8,9,2,3,0,6,4,1,5,11,12]⟩,⟨EFLM36Tree.T094.g768,[7,10,9,8,3,2,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T094.g768,[8,10,7,9,2,4,1,6,3,0,5,11,12]⟩,⟨EFLM36Tree.T078.g634,[9,10,7,8,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[7,10,9,8,3,2,0,4,1,6,5,11,12]⟩,⟨EFLM36Tree.T094.g767,[7,10,9,8,3,2,0,4,5,6,1,11,12]⟩,⟨EFLM36Tree.T078.g637,[8,10,9,7,5,2,0,4,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g727,[7,10,9,8,4,2,3,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T089.g728,[7,10,9,8,4,2,3,6,1,5,0,11,12]⟩,⟨EFLM36Tree.T078.g634,[7,10,9,8,4,2,3,1,5,0,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[7,10,9,8,4,2,3,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [34,21,20,20,18,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N071

namespace EFLM36Bulk.D002N072
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T090.g729,[8,10,7,9,2,0,1,4,3,5,6,11,12]⟩,⟨EFLM36Tree.T089.g725,[8,10,7,9,2,0,5,4,3,1,6,11,12]⟩,⟨EFLM36Tree.T094.g767,[7,10,8,9,2,3,0,4,1,5,6,11,12]⟩,⟨EFLM36Tree.T094.g765,[7,10,8,9,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g637,[8,10,7,9,2,5,0,4,3,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[7,10,8,9,2,3,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [34,21,20,20,19,17,16,16,0,0] [3,0,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N072

namespace EFLM36Bulk.D002N073
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g728,[8,10,7,9,2,3,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T089.g727,[8,10,7,9,2,3,0,5,4,1,6,11,12]⟩,⟨EFLM36Tree.T095.g769,[7,10,8,9,2,3,0,4,1,5,6,11,12]⟩,⟨EFLM36Tree.T094.g766,[7,10,8,9,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[9,10,7,8,3,4,1,5,2,0,6,11,12]⟩,⟨EFLM36Tree.T089.g728,[7,10,8,9,2,3,4,6,0,1,5,11,12]⟩,⟨EFLM36Tree.T089.g727,[7,10,8,9,2,3,4,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T078.g634,[7,10,8,9,2,3,4,1,5,0,6,11,12]⟩,⟨EFLM36Tree.T078.g638,[7,10,9,8,3,4,2,5,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [34,21,21,20,18,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N073

namespace EFLM36Bulk.D002N074
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g726,[8,10,7,9,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g635,[7,10,8,9,2,3,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [34,21,21,20,19,16,16,16,0,0] [3,0,0,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N074

namespace EFLM36Bulk.D002N075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g724,[7,10,8,9,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T078.g636,[7,10,8,9,2,3,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [34,21,21,21,18,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N075

namespace EFLM36Bulk.D002N076
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,20,20,20,18,17,17,16,0,0] [2,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,false,true,false,false,true,false,false],[false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N077.done,EFLM36Bulk.D002N078.done,EFLM36Bulk.D002N079.done,EFLM36Bulk.D002N080.done,EFLM36Bulk.D002N081.done,EFLM36Bulk.D002N082.done,EFLM36Bulk.D002N083.done,EFLM36Bulk.D002N084.done,True.intro⟩
end EFLM36Bulk.D002N076
