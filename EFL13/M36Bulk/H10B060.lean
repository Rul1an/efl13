module
public import EFL13.M36Bulk.H09B031
public import EFL13.M36Bulk.H09B032
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T118
@[expose] public section

namespace EFLM36Bulk.D011N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g20,[7,1,6,4,5,0,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,4,6,1,0,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g18,[7,4,0,5,1,6,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,38,36,20,17,0,0,0,0,0] [1,2,3,1,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N010

namespace EFLM36Bulk.D011N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g19,[7,4,6,1,0,5,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,38,36,21,16,0,0,0,0,0] [1,2,3,0,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N011

namespace EFLM36Bulk.D011N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g20,[7,1,4,6,5,0,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,4,1,6,0,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g19,[7,4,1,6,0,5,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g18,[7,1,4,5,6,0,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g13,[7,1,4,5,6,2,3,0,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g18,[7,4,1,5,0,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g13,[7,4,1,5,2,6,3,0,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,38,37,20,16,0,0,0,0,0] [1,2,2,1,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N012

namespace EFLM36Bulk.D011N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g18,[7,4,5,0,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g18,[7,4,5,1,0,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g13,[7,4,5,1,2,6,3,0,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,39,36,20,16,0,0,0,0,0] [1,1,3,1,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N013

namespace EFLM36Bulk.D025N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false]] 10 [20,20,20,20,20,20,18,17,16,0] [1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N004.done,EFLM36Bulk.D025N009.done,EFLM36Bulk.D025N010.done,EFLM36Bulk.D025N011.done,True.intro⟩
end EFLM36Bulk.D025N003

namespace EFLM36Bulk.D025N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,2,3,5,6,4,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,5,6,0,7,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,5,4,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,5,4,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,5,0,7,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,5,0,7,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,3,6,1,7,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,4,5,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,4,5,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,4,0,7,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,0,7,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,0,7,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,3,1,7,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,3,0,7,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,3,1,7,2,8,6,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,0,7,3,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,0,7,3,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,1,7,3,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,2,0,7,3,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,1,7,3,2,8,6,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,5,1,7,2,8,3,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false]] 10 [20,20,20,20,20,20,19,16,16,0] [1,1,1,1,1,1,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N017

namespace EFLM36Bulk.D025N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,20,20,20,18,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N019.done,True.intro⟩
end EFLM36Bulk.D025N018

namespace EFLM36Bulk.D025N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,20,20,20,16,16,16,0] [1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N029.done,EFLM36Bulk.D025N037.done,True.intro⟩
end EFLM36Bulk.D025N028
