module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T118
@[expose] public section

namespace EFLM36Bulk.D025N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,6,4,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,6,2,4,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,6,1,7,4,5,2,8,9,0,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,4,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,4,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,6,5,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,2,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,5,2,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,6,5,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,6,1,7,4,2,8,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,6,2,8,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,6,2,8,5,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false]] 7 [160,160,160,144,136,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N013

namespace EFLM36Bulk.D025N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,0,7,4,5,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,4,5,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,5,6,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,4,2,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,5,2,8,6,9,10,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false]] 7 [160,160,160,144,137,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N014

namespace EFLM36Bulk.D025N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,0,7,2,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,2,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,5,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,0,7,2,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,5,2,8,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false]] 7 [160,160,160,145,136,128,0] [1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N015

namespace EFLM36Bulk.D025N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,3,6,1,7,2,8,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,2,8,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,2,8,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,1,7,2,8,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,1,7,2,8,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,4,5,0,6,1,7,2,8,9,10,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false]] 7 [161,160,160,144,136,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N016

namespace EFLM36Bulk.D025N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,6,4,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,6,2,4,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,6,4,5,2,8,9,0,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,4,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,4,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,6,5,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,2,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,5,2,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,6,5,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,6,4,2,8,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,6,2,8,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,6,2,8,5,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [160,160,160,144,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N021

namespace EFLM36Bulk.D025N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,0,7,3,4,5,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,4,5,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,5,6,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,4,2,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,5,2,8,6,9,10,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [160,160,160,144,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N022

namespace EFLM36Bulk.D025N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,0,7,3,2,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,2,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,5,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,3,2,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,5,2,8,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [160,160,160,145,130,128,0] [1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N023

namespace EFLM36Bulk.D025N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,3,1,7,6,2,8,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,2,8,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,2,8,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,4,2,8,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,3,2,8,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,4,0,6,5,1,7,2,8,9,10,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [161,160,160,144,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N024

namespace EFLM36Bulk.D025N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,6,4,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,6,2,4,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,6,4,5,2,8,9,0,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,4,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,4,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,6,5,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,2,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,5,2,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,6,5,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,6,4,2,8,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,6,2,8,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,6,2,8,5,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [160,160,160,132,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N031

namespace EFLM36Bulk.D025N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,0,7,1,3,4,5,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,4,5,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,5,6,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,4,2,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,5,2,8,6,9,10,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [160,160,160,132,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N032

namespace EFLM36Bulk.D025N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,0,7,1,3,2,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,2,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,5,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,3,2,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,5,2,8,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [160,160,160,133,130,128,0] [1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N033

namespace EFLM36Bulk.D025N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,1,7,3,6,2,8,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,2,8,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,2,8,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,4,2,8,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,3,2,8,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,4,5,1,7,2,8,9,10,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [161,160,160,132,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N034
