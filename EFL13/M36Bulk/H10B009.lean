module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T135
public import EFL13.M36Tree.T136
public import EFL13.M36Tree.T144
public import EFL13.M36Tree.T145
public import EFL13.M36Tree.T146
@[expose] public section

namespace EFLM36Bulk.D001N196
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1094,[9,11,10,4,5,2,3,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1170,[9,11,10,3,4,6,2,1,8,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1101,[8,11,10,2,3,4,5,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1175,[9,11,10,3,4,1,6,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,21,18,18,16,16,16,16,16,0] [0,0,1,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N196

namespace EFLM36Bulk.D001N198
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T146.g1183,[0,10,11,5,7,3,6,4,2,8,1,9,12]⟩,⟨EFLM36Tree.T146.g1183,[0,10,11,5,7,3,4,6,2,8,9,1,12]⟩,⟨EFLM36Tree.T146.g1182,[10,0,11,5,4,7,6,3,9,2,1,8,12]⟩,⟨EFLM36Tree.T136.g1097,[7,10,11,2,0,3,4,5,6,8,9,1,12]⟩,⟨EFLM36Tree.T135.g1090,[10,6,11,1,4,0,5,2,8,7,9,3,12]⟩,⟨EFLM36Tree.T135.g1090,[6,10,11,1,0,4,5,2,7,8,9,3,12]⟩,⟨EFLM36Tree.T135.g1090,[10,6,11,1,4,0,2,5,8,7,9,3,12]⟩,⟨EFLM36Tree.T135.g1090,[6,10,11,1,0,4,2,5,7,8,9,3,12]⟩,⟨EFLM36Tree.T146.g1177,[0,10,11,5,7,4,1,6,2,9,8,3,12]⟩,⟨EFLM36Tree.T135.g1091,[6,10,11,1,0,2,4,5,7,8,9,3,12]⟩,⟨EFLM36Tree.T144.g1163,[8,10,11,3,2,4,1,6,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[0,10,11,5,7,1,6,4,2,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1165,[8,10,11,3,2,1,6,4,9,0,5,7,12]⟩,⟨EFLM36Tree.T146.g1178,[10,0,11,5,1,7,6,4,2,9,8,3,12]⟩,⟨EFLM36Tree.T144.g1165,[10,8,11,3,1,2,6,4,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1162,[10,0,11,5,1,9,6,4,2,7,8,3,12]⟩,⟨EFLM36Tree.T146.g1181,[10,1,11,6,3,8,5,4,0,9,7,2,12]⟩,⟨EFLM36Tree.T145.g1172,[10,1,11,6,2,8,3,4,9,0,5,7,12]⟩,⟨EFLM36Tree.T144.g1161,[10,0,11,5,4,9,1,6,2,7,8,3,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [22,20,18,17,17,16,16,16,16,0] [0,1,1,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N198

namespace EFLM36Bulk.D001N199
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1095,[10,9,11,4,2,5,3,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1171,[10,9,11,3,2,4,6,8,1,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1100,[10,8,11,2,4,3,5,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1176,[10,9,11,3,1,4,6,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [22,20,19,17,16,16,16,16,16,0] [0,1,0,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N199

namespace EFLM36Bulk.D001N200
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T135.g1095,[9,10,11,4,5,2,3,7,8,0,1,6,12]⟩,⟨EFLM36Tree.T145.g1171,[9,10,11,3,4,2,6,8,1,0,5,7,12]⟩,⟨EFLM36Tree.T136.g1100,[8,10,11,2,3,4,5,9,0,6,7,1,12]⟩,⟨EFLM36Tree.T145.g1176,[9,10,11,3,4,1,6,0,5,7,8,2,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [22,21,18,17,16,16,16,16,16,0] [0,0,1,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N200

namespace EFLM36Bulk.D001N201
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T136.g1099,[9,10,11,3,4,5,0,6,7,1,2,8,12]⟩,⟨EFLM36Tree.T145.g1169,[9,10,11,2,3,4,0,5,7,1,6,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [22,21,19,16,16,16,16,16,16,0] [0,0,0,2,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N201

namespace EFLM36Bulk.D002N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g568,[9,10,8,7,2,3,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T071.g584,[9,10,8,7,1,2,3,6,4,5,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [34,20,20,20,20,19,19,17,0,0] [3,1,1,1,1,0,0,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N011

namespace EFLM36Bulk.D002N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g566,[9,10,7,8,2,4,0,6,3,5,1,11,12]⟩,⟨EFLM36Tree.T070.g569,[9,10,8,7,4,2,3,0,5,6,1,11,12]⟩,⟨EFLM36Tree.T071.g580,[9,10,8,7,4,1,2,6,5,3,0,11,12]⟩,⟨EFLM36Tree.T072.g585,[9,10,8,7,4,1,2,3,5,6,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,true,false,false,false,true,false,true,false,false]] 10 [34,21,20,20,20,19,18,17,0,0] [3,0,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N012

namespace EFLM36Bulk.D002N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g577,[9,10,7,8,1,4,5,6,2,3,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [34,21,20,20,20,19,19,16,0,0] [3,0,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N013

namespace EFLM36Bulk.D002N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g568,[9,10,7,8,2,3,0,6,4,5,1,11,12]⟩,⟨EFLM36Tree.T070.g569,[9,10,7,8,2,3,4,0,5,6,1,11,12]⟩,⟨EFLM36Tree.T071.g577,[9,10,8,7,4,5,1,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T069.g563,[9,10,7,8,2,3,4,5,0,6,1,11,12]⟩,⟨EFLM36Tree.T071.g581,[9,10,8,7,4,5,1,2,3,6,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,false,true,false,false]] 10 [34,21,21,20,20,18,18,17,0,0] [3,0,0,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N014

namespace EFLM36Bulk.D002N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g580,[9,10,7,8,1,2,4,6,3,5,0,11,12]⟩,⟨EFLM36Tree.T071.g581,[9,10,7,8,1,2,4,5,3,6,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [34,21,21,20,20,19,18,16,0,0] [3,0,0,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N015

namespace EFLM36Bulk.D002N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g584,[9,10,7,8,1,2,3,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T072.g585,[9,10,7,8,1,2,3,4,5,6,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [34,21,21,21,20,18,18,16,0,0] [3,0,0,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N016

namespace EFLM36Bulk.D002N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g687,[9,7,8,10,0,5,1,6,2,3,4,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,10,8,7,3,1,0,5,4,6,2,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,10,8,7,3,0,5,1,4,6,2,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,8,10,7,3,1,0,5,4,2,6,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,8,10,7,3,0,5,1,4,2,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[9,8,10,7,2,3,1,5,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[9,8,10,7,2,3,5,1,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g695,[9,8,10,7,2,3,1,6,4,0,5,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,true,false,true,false,false]] 10 [35,20,20,20,20,19,18,17,0,0] [2,1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N017
