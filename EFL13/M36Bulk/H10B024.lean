module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N349
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g903,[10,0,4,9,5,6,3,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[9,0,4,10,2,6,3,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[9,0,4,10,1,6,5,2,7,8,3,11,12]⟩,⟨EFLM36Tree.T111.g901,[9,0,4,10,3,6,1,5,7,8,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,20,19,16,16,16,16,16,0,0] [1,1,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N349

namespace EFLM36Bulk.D002N350
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g903,[0,10,4,9,6,5,3,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[0,9,4,10,6,2,3,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[0,9,4,10,6,1,5,2,7,8,3,11,12]⟩,⟨EFLM36Tree.T111.g901,[9,0,10,4,3,6,1,5,7,8,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,21,18,16,16,16,16,16,0,0] [1,0,1,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N350

namespace EFLM36Bulk.D003N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [34,32,21,20,20,19,17,0,0,0] [3,4,0,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N018

namespace EFLM36Bulk.D003N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false]] 10 [34,32,21,21,20,18,17,0,0,0] [3,4,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N019

namespace EFLM36Bulk.D003N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [34,32,21,21,20,19,16,0,0,0] [3,4,0,0,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N020

namespace EFLM36Bulk.D003N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,32,21,21,21,18,16,0,0,0] [3,4,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N021

namespace EFLM36Bulk.D003N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[7,9,6,5,8,1,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[7,9,6,5,8,0,1,4,3,2,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [34,33,20,20,20,19,17,0,0,0] [3,3,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N022

namespace EFLM36Bulk.D003N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[7,9,5,6,8,1,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T039.g326,[7,9,5,6,8,1,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[7,9,5,6,8,0,2,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[7,9,6,5,8,2,0,1,4,3,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [34,33,21,20,20,18,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N023

namespace EFLM36Bulk.D003N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[7,9,6,5,8,2,0,4,3,1,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [34,33,21,20,20,19,16,0,0,0] [3,3,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N024

namespace EFLM36Bulk.D003N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[7,9,5,6,8,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[7,9,5,6,8,0,1,2,4,3,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [34,33,21,21,20,18,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N025

namespace EFLM36Bulk.D003N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[8,0,7,9,6,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[8,0,7,9,6,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,32,20,20,20,19,17,0,0,0] [2,4,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N026

namespace EFLM36Bulk.D003N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[6,9,7,0,8,1,2,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T033.g271,[6,9,7,0,8,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T035.g288,[7,9,6,0,8,1,5,3,4,2,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false]] 10 [35,32,21,20,20,18,17,0,0,0] [2,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N027
