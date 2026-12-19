module
public import EFL13.M36Bulk.H07B005
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T083
public import EFL13.M36Tree.T091
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T118
@[expose] public section

namespace EFLM36Bulk.D008N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g741,[10,9,0,5,1,6,4,3,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g741,[10,9,0,5,1,6,4,2,3,7,8,11,12]⟩,⟨EFLM36Tree.T083.g679,[10,9,7,3,1,6,4,0,5,2,8,11,12]⟩,⟨EFLM36Tree.T091.g739,[10,9,0,5,1,6,2,3,4,7,8,11,12]⟩,⟨EFLM36Tree.T083.g680,[10,9,7,3,1,6,5,0,4,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,72,68,64,0,0] [0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N049

namespace EFLM36Bulk.D025N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,5,6,4,2,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,6,4,0,7,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,6,2,4,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,6,2,0,7,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,6,0,7,4,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,6,0,7,2,4,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,6,4,5,1,7,2,8,9,0,10,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false]] 8 [80,80,80,80,72,68,67,0] [1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N005

namespace EFLM36Bulk.D025N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,5,4,6,2,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,4,6,0,7,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,4,2,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,4,2,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,4,0,7,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,4,0,7,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,6,5,1,7,2,8,9,10,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false]] 8 [80,80,80,80,72,69,66,0] [1,1,1,1,1,0,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N006

namespace EFLM36Bulk.D025N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,5,2,6,4,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,2,6,0,7,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,2,4,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,2,4,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,2,0,7,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,2,0,7,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,6,5,1,7,2,8,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false,false]] 8 [80,80,80,80,73,68,66,0] [1,1,1,1,0,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N007

namespace EFLM36Bulk.D025N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,6,4,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,6,2,4,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,6,4,1,7,5,2,8,9,0,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,4,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,4,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,6,1,7,5,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,2,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,5,0,7,2,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,6,1,7,5,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,6,4,1,7,2,8,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,6,1,7,2,8,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,6,1,7,2,8,5,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false]] 8 [81,80,80,80,72,68,66,0] [0,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N008

namespace EFLM36Bulk.D025N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false]] 8 [80,80,80,80,72,68,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N013.done,EFLM36Bulk.D025N014.done,EFLM36Bulk.D025N015.done,EFLM36Bulk.D025N016.done,True.intro⟩
end EFLM36Bulk.D025N012

namespace EFLM36Bulk.D025N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,80,80,72,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N021.done,EFLM36Bulk.D025N022.done,EFLM36Bulk.D025N023.done,EFLM36Bulk.D025N024.done,True.intro⟩
end EFLM36Bulk.D025N020

namespace EFLM36Bulk.D025N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,0,7,2,3,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,2,3,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,5,3,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,0,7,2,3,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,5,3,2,8,6,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,5,2,8,3,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,80,80,80,73,64,64,0] [1,1,1,1,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N025

namespace EFLM36Bulk.D025N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,3,1,7,2,8,6,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,2,8,4,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,2,8,3,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,1,7,2,8,4,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,2,8,3,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,4,0,6,1,7,5,2,8,9,10,3,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,1,7,2,8,5,3,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,4,0,6,1,7,2,8,5,9,10,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,80,80,72,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N026

namespace EFLM36Bulk.D025N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,80,80,66,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N031.done,EFLM36Bulk.D025N032.done,EFLM36Bulk.D025N033.done,EFLM36Bulk.D025N034.done,True.intro⟩
end EFLM36Bulk.D025N030

namespace EFLM36Bulk.D025N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,0,7,1,2,3,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,2,3,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,5,3,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,0,7,1,2,3,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,5,3,2,8,6,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,5,2,8,3,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,80,80,80,67,64,64,0] [1,1,1,1,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N035

namespace EFLM36Bulk.D025N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,1,7,3,2,8,6,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,2,8,4,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,2,8,3,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,3,2,8,4,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,2,8,3,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,4,1,7,5,2,8,9,10,3,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,4,2,8,5,3,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,4,1,7,2,8,5,9,10,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,80,80,66,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N036
