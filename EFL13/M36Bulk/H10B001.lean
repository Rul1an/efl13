module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T113
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T119
@[expose] public section

namespace EFLM36Bulk.D001N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T113.g913,[11,10,9,6,1,2,7,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T113.g913,[11,10,9,6,1,7,2,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[11,10,9,6,2,0,7,3,4,5,1,8,12]⟩,⟨EFLM36Tree.T113.g913,[11,10,9,6,7,1,2,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[11,10,9,6,0,7,2,3,4,5,1,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,false,false,false,true,true,true,false,false,false]] 10 [21,20,20,20,19,19,19,18,16,0] [0,1,1,1,0,0,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N006

namespace EFLM36Bulk.D001N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g963,[10,11,9,3,4,6,1,5,7,2,8,0,12]⟩,⟨EFLM36Tree.T119.g963,[10,11,9,3,4,1,6,5,7,2,8,0,12]⟩,⟨EFLM36Tree.T119.g965,[10,11,9,3,4,1,2,5,7,8,6,0,12]⟩,⟨EFLM36Tree.T119.g962,[10,11,9,3,4,1,7,5,6,2,8,0,12]⟩,⟨EFLM36Tree.T119.g962,[10,11,9,3,4,1,7,5,2,8,6,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,true,false,false,true,false,false,false,true,false]] 10 [21,21,20,20,19,18,18,18,17,0] [0,0,1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N007

namespace EFLM36Bulk.D001N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g912,[10,11,9,3,4,1,2,5,6,0,7,8,12]⟩,⟨EFLM36Tree.T113.g914,[10,11,9,3,4,1,0,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T113.g914,[10,11,9,3,4,0,1,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T112.g912,[11,10,9,5,6,0,7,3,4,1,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,true,false,false,true,true,false,false,false,false]] 10 [21,21,20,20,19,19,18,18,16,0] [0,0,1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N008

namespace EFLM36Bulk.D001N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g961,[9,11,10,3,4,5,0,1,7,2,8,6,12]⟩,⟨EFLM36Tree.T119.g964,[9,11,10,3,4,5,0,6,7,2,8,1,12]⟩,⟨EFLM36Tree.T119.g964,[9,11,10,3,4,5,0,6,2,8,7,1,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,true,true,false,false,false,false,false,true,false]] 10 [21,21,21,20,18,18,18,18,17,0] [0,0,0,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N009

namespace EFLM36Bulk.D001N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g911,[10,11,9,3,4,5,1,6,2,0,7,8,12]⟩,⟨EFLM36Tree.T112.g911,[10,11,9,3,4,5,1,6,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g913,[10,11,9,3,4,5,0,6,7,1,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,true,true,false,true,false,false,false,false,false]] 10 [21,21,21,20,19,18,18,18,16,0] [0,0,0,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N010

namespace EFLM36Bulk.D001N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g910,[9,11,10,3,4,5,6,1,2,0,7,8,12]⟩,⟨EFLM36Tree.T112.g910,[9,11,10,3,4,5,6,1,0,7,2,8,12]⟩,⟨EFLM36Tree.T112.g910,[9,11,10,3,4,5,6,0,7,1,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false],[true,true,true,true,false,false,false,false,false,false]] 10 [21,21,21,21,18,18,18,18,16,0] [0,0,0,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N011

namespace EFLM36Bulk.D001N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g965,[11,9,10,5,7,8,6,3,4,0,1,2,12]⟩,⟨EFLM36Tree.T119.g965,[11,9,10,5,7,6,8,3,4,0,1,2,12]⟩,⟨EFLM36Tree.T119.g963,[11,9,10,5,7,2,8,3,4,0,1,6,12]⟩,⟨EFLM36Tree.T119.g965,[11,9,10,5,6,7,8,3,4,0,1,2,12]⟩,⟨EFLM36Tree.T119.g962,[11,9,10,5,6,2,8,3,4,0,1,7,12]⟩,⟨EFLM36Tree.T119.g963,[11,9,10,5,2,8,7,3,4,0,1,6,12]⟩,⟨EFLM36Tree.T119.g962,[11,9,10,5,2,8,6,3,4,0,1,7,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,true,false]] 10 [22,20,20,20,19,19,18,17,17,0] [0,1,1,1,0,0,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N013

namespace EFLM36Bulk.D001N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T113.g913,[11,9,10,6,1,2,7,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T113.g913,[11,9,10,6,1,7,2,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[11,9,10,6,2,0,7,3,4,5,1,8,12]⟩,⟨EFLM36Tree.T113.g913,[11,9,10,6,7,1,2,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[11,9,10,6,0,7,2,3,4,5,1,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,true,true,false,false]] 10 [22,20,20,20,19,19,19,17,16,0] [0,1,1,1,0,0,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N014

namespace EFLM36Bulk.D001N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g966,[9,10,11,3,4,0,1,5,2,8,6,7,12]⟩,⟨EFLM36Tree.T119.g967,[9,10,11,3,4,1,0,5,6,2,7,8,12]⟩,⟨EFLM36Tree.T119.g967,[9,10,11,3,4,0,1,5,6,2,7,8,12]⟩,⟨EFLM36Tree.T119.g966,[9,11,10,4,3,0,1,5,6,7,2,8,12]⟩,⟨EFLM36Tree.T119.g966,[10,9,11,3,5,2,8,4,0,1,6,7,12]⟩,⟨EFLM36Tree.T118.g960,[9,10,11,3,4,0,6,5,1,7,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,false,false,true,false,false,true,true,false]] 10 [22,21,20,20,19,18,18,17,17,0] [0,0,1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N015

namespace EFLM36Bulk.D001N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T113.g920,[11,9,10,5,6,1,2,3,4,0,7,8,12]⟩,⟨EFLM36Tree.T113.g918,[11,9,10,5,6,2,7,3,4,1,0,8,12]⟩,⟨EFLM36Tree.T113.g918,[11,10,9,6,5,2,7,3,4,0,1,8,12]⟩,⟨EFLM36Tree.T113.g918,[11,9,10,5,6,7,2,3,4,1,0,8,12]⟩,⟨EFLM36Tree.T113.g918,[11,10,9,6,5,7,2,3,4,0,1,8,12]⟩,⟨EFLM36Tree.T113.g917,[11,9,10,5,6,0,7,3,4,1,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,false,false,true,true,false,true,false,false]] 10 [22,21,20,20,19,19,18,17,16,0] [0,0,1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N016

namespace EFLM36Bulk.D001N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g925,[11,9,10,5,6,7,1,2,3,4,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,false,false,true,true,true,false,false,false]] 10 [22,21,20,20,19,19,19,16,16,0] [0,0,1,1,0,0,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N017

namespace EFLM36Bulk.D001N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g963,[9,11,10,5,3,4,0,7,2,8,6,1,12]⟩,⟨EFLM36Tree.T119.g963,[9,11,10,5,3,4,0,2,8,7,6,1,12]⟩,⟨EFLM36Tree.T119.g965,[9,11,10,5,3,4,0,6,7,8,1,2,12]⟩,⟨EFLM36Tree.T119.g962,[9,11,10,5,3,4,0,6,2,8,1,7,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,false,false,false,false,true,true,false]] 10 [22,21,21,20,18,18,18,17,17,0] [0,0,0,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N018
