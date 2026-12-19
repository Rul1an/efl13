module
public import EFL13.M36Bulk.H08B009
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T136
@[expose] public section

namespace EFLM36Bulk.D025N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,2,5,6,4,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,5,6,0,7,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,5,4,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,5,4,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,5,0,7,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,5,0,7,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,5,6,1,7,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,4,5,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,4,5,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,4,0,7,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,0,7,5,6,4,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,0,7,5,4,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,5,1,7,6,2,8,10,9,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,2,0,7,4,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,4,3,5,1,7,2,8,6,10,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,40,40,37,34,32,0] [1,1,1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N010

namespace EFLM36Bulk.D025N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,40,40,36,34,32,0] [0,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N012.done,True.intro⟩
end EFLM36Bulk.D025N011

namespace EFLM36Bulk.D025N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,40,40,40,36,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N020.done,EFLM36Bulk.D025N025.done,EFLM36Bulk.D025N026.done,True.intro⟩
end EFLM36Bulk.D025N019

namespace EFLM36Bulk.D025N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,40,40,33,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N030.done,EFLM36Bulk.D025N035.done,EFLM36Bulk.D025N036.done,True.intro⟩
end EFLM36Bulk.D025N029

namespace EFLM36Bulk.D025N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T118.g955,[11,1,7,2,8,3,6,4,5,9,0,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,2,8,3,4,6,5,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,2,8,4,3,6,5,10,9,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,2,8,3,4,5,6,9,10,0,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,2,8,4,3,5,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,1,7,4,5,2,8,9,10,3,12]⟩,⟨EFLM36Tree.T118.g955,[11,1,7,2,8,4,5,3,6,10,9,0,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,1,7,4,2,8,5,9,10,3,12]⟩,⟨EFLM36Tree.T117.g948,[11,0,6,1,7,2,8,4,5,9,10,3,12]⟩,⟨EFLM36Tree.T136.g1104,[11,1,6,2,7,3,8,4,9,0,5,10,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,40,40,32,32,32,0] [0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N037
